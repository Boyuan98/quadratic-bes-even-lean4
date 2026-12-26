module
public import GreedyTest
@[expose] public section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}

def rest (C : Finset ι) (x f : ι) := (C.erase x).erase f

lemma restSub : rest C x f ⊆ C := (erase_subset _ _).trans (erase_subset _ _)
@[simp] lemma mem_rest : i ∈ rest C x f ↔ i ≠ f ∧ i ≠ x ∧ i ∈ C := by simp [rest]

lemma restSize (v : x ∈ C) (u : f ∈ C.erase x) : (rest C x f).card+2 = C.card := by
  unfold rest
  have := card_erase_add_one v
  have := card_erase_add_one u
  omega

lemma expanded (m : x ∈ X) (v : x ∈ C) (u : f ∈ C.erase x) (Y : Finset ι) :
    insert f X ∪ (Y ∪ rest C x f) = (X ∪ Y) ∪ C := by
  have e : insert x (insert f (rest C x f)) = C := by rw [rest,insert_erase u,insert_erase v]
  conv => rhs;rw [← e]
  ext i
  simp only [mem_union,mem_insert]
  grind

lemma Board.Fresh.test (h : H.Fresh (X ∪ Y) C x) (c : H.Crit C) (m : x ∈ X)
    (v : x ∈ C) (u : f ∈ C.erase x) (t : H.Test X Y) :
    H.Test (insert f X) (Y ∪ rest C x f) := by
  have sub : rest C x f ⊆ C.erase x := erase_subset _ _
  have d := h.sep c v
  have xy : x ∈ X ∪ Y := mem_union_left _ m
  have old := disjoint_left.mp d
  have fd := old u
  have sd : Disjoint (insert f X) (Y ∪ rest C x f) := by
    apply disjoint_left.mpr
    intro i a b
    rcases mem_insert.mp a with rfl|w <;> rcases mem_union.mp b with y|z
    · exact fd (mem_union_right _ y)
    · exact (mem_rest.mp z).1 rfl
    · exact disjoint_left.mp t.dis w y
    exact old (sub z) (mem_union_left _ w)
  refine testOf sd ?_ ?_ ?_ <;> rw [expanded m v u]
  · exact h.linear c xy v t.lin
  · intro i a y b ne
    have a' : i ∈ X ∪ Y ∨ i ∈ C.erase x := by
      rcases mem_union.mp a with o|o
      · exact .inl o
      by_cases eq : i = x
      · exact .inl (eq.symm ▸ xy)
      exact .inr (mem_erase.mpr ⟨eq,o⟩)
    rcases a' with w|w <;> rcases mem_union.mp b with l|l
    · exact t.separate w l ne
    · exact Disjoint.mono_left (paidMem w) (h.charge c v (sub l)).symm
    · exact Disjoint.mono_right (paidMem (mem_union_right X l)) (h.charge c v w)
    exact pairDis (c.pair (mem_of_mem_erase w) (restSub l) ne)
  intro D g a z q
  by_cases o : D ⊆ X ∪ Y
  · refine t.avoid g o z ?_
    intro i p
    rcases mem_insert.mp (q p) with rfl|y
    · exact mem_insert_self _ _
    exact mem_insert_of_mem ((mem_union.mp y).resolve_right (fun l => old (sub l) (o p)))
  have eq := h.unique c xy v t.lin g a o
  subst D
  have xz := (mem_insert.mp (q v)).resolve_right (disjoint_left.mp sd (mem_insert_of_mem m))
  have fz := (mem_insert.mp (q (mem_of_mem_erase u))).resolve_right
    (disjoint_left.mp sd (mem_insert_self _ _))
  exact (mem_erase.mp u).1 (fz.trans xz.symm)

lemma Board.Fresh.stats (h : H.Fresh (X ∪ Y) C x) (c : H.Crit C)
    (v : x ∈ C) (u : f ∈ C.erase x) :
    (insert f X).card = X.card+1 ∧
    (Y ∪ rest C x f).card = Y.card+(C.card-2) ∧
    (H.paid (insert f X)).card = (H.paid X).card+j ∧
    Disjoint Y (rest C x f) := by
  have d := h.sep c v
  have s : Disjoint Y (rest C x f) :=
    Disjoint.mono subset_union_right (erase_subset f _) d.symm
  have b := Disjoint.mono_right (paidMono (subset_union_left (s₁:=X) (s₂:=Y))) (h.charge c v u)
  have g := restSize v u
  have n : f ∉ X := fun w => disjoint_left.mp d u (mem_union_left _ w)
  rw [card_insert_of_notMem n,card_union_of_disjoint s,paidIns,card_union_of_disjoint b,H.charge]
  exact ⟨rfl,by omega,by omega,s⟩

end
end BES.Greedy
end
