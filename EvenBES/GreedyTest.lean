module
public import GreedyRoot
@[expose] public section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}

lemma Board.Test.avoid (t : H.Test X Y) (c : H.Crit C) (u : C ⊆ X ∪ Y) (z : ι) :
    ¬ C ⊆ insert z Y := by
  intro s
  by_cases m : z ∈ X
  · by_cases n : z ∈ C
    · exact (t.free _ m).2 C c n
        (fun i h => (mem_insert.mp (s (mem_of_mem_erase h))).resolve_left (mem_erase.mp h).1)
    exact t.ind.noCrit c (fun _ h => (mem_insert.mp (s h)).resolve_left (fun e => n (e ▸ h)))
  apply t.ind.noCrit c
  intro i h
  rcases mem_insert.mp (s h) with rfl|w
  · exact (mem_union.mp (u h)).resolve_left m
  exact w

lemma Board.Test.separate (t : H.Test X Y) (w : i ∈ X ∪ Y) (m : y ∈ Y) (n : i ≠ y) :
    Disjoint (H.pay i) (H.pay y) := by
  rcases mem_union.mp w with a|a
  · exact Disjoint.mono_right (paidMem m) (t.free _ a).1
  exact Disjoint.mono_right (paidMem (mem_erase.mpr ⟨n.symm,m⟩)) (t.ind _ a).1

lemma testOf (d : Disjoint X Y) (l : H.Linear (X ∪ Y))
    (s : ∀ i ∈ X ∪ Y, ∀ y ∈ Y, i ≠ y → Disjoint (H.pay i) (H.pay y))
    (c : ∀ C, H.Crit C → C ⊆ X ∪ Y → ∀ z, ¬ C ⊆ insert z Y) : H.Test X Y := by
  have g : ∀ i ∈ X ∪ Y, H.Free (Y.erase i) i := by
    intro i m
    refine ⟨disjoint_left.mpr ?_,?_⟩
    · intro p u v
      obtain ⟨y,w,h⟩ := mem_biUnion.mp v
      exact disjoint_left.mp (s i m y (mem_of_mem_erase w) (mem_erase.mp w).1.symm) u h
    intro D b a h
    have sub : D ⊆ insert i Y := by
      rw [← insert_erase a]
      exact insert_subset_insert i (h.trans (erase_subset _ _))
    exact c D b (sub.trans (insert_subset m subset_union_right)) i sub
  refine ⟨l,fun _ m => g _ (mem_union_right _ m),fun i m => ?_⟩
  simpa [erase_eq_of_notMem (disjoint_left.mp d m)] using g i (mem_union_left _ m)

lemma Board.Test.addPay (t : H.Test X Y) (h : p ∈ H.paid X) (m : p ∈ H.pay f)
    (e : H.pt f ∩ H.v (X ∪ Y) = p) :
    H.Test (insert f X) Y ∧ f ∉ X ∪ Y ∧
    (H.paid (insert f X)).card+1 = (H.paid X).card+j := by
  have pc := (pairInfo h).2
  have nf : f ∉ X ∪ Y := by
    intro g
    have a := congrArg card e
    rw [inter_eq_left.mpr (vMem g),H.ar,pc] at a
    have := H.rp
    omega
  have uniq : ∀ q ∈ H.pay f, q ∈ H.paid (X ∪ Y) → q = p := by
    intro q u v
    obtain ⟨w,g⟩ := pairInfo v
    have sub := subset_inter (mem_powersetCard.mp (H.inside _ u)).1 w
    rw [e] at sub
    exact eq_of_subset_of_card_le sub (by omega)
  have pay : Disjoint (H.pay f) (H.paid Y) := by
    apply disjoint_left.mpr
    intro q u v
    obtain rfl := uniq q u (paidMono subset_union_right v)
    obtain ⟨i,a,b⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (t.free i a).1 b v
  have z : H.pay f ∩ H.paid X = {p} := by
    ext q
    exact ⟨fun a => mem_singleton.mpr (uniq q (mem_inter.mp a).1
      (paidMono subset_union_left (mem_inter.mp a).2)),by
        intro g;rw [mem_singleton] at g;subst q;exact mem_inter.mpr ⟨m,h⟩⟩
  have cc := card_union_add_card_inter (H.pay f) (H.paid X)
  rw [z,card_singleton,H.charge,← paidIns] at cc
  refine ⟨?_,nf,by omega⟩
  have fd : Disjoint (insert f X) Y :=
    disjoint_left.mpr (fun _ m n => by
      rcases mem_insert.mp m with rfl|r
      · exact nf (mem_union_right _ n)
      exact disjoint_left.mp t.dis r n)
  apply testOf fd
  · rw [insert_union]
    have l : ∀ i ∈ X ∪ Y, (H.pt f ∩ H.pt i).card ≤ 2 := by
      intro i w
      exact (card_le_card (inter_subset_inter Subset.rfl (vMem w))).trans (by rw [e,pc])
    intro i a y b n
    rcases mem_insert.mp a with rfl|u <;> rcases mem_insert.mp b with rfl|v
    · contradiction
    · exact l _ v
    · rw [inter_comm];exact l _ u
    exact t.lin _ u _ v n
  · rw [insert_union]
    intro i a y b n
    rcases mem_insert.mp a with rfl|u
    · exact Disjoint.mono_right (paidMem b) pay
    exact t.separate u b n
  rw [insert_union]
  intro C c u
  by_cases a : f ∈ C
  · have z' : C.erase f ⊆ X ∪ Y := fun _ w =>
      (mem_insert.mp (u (mem_of_mem_erase w))).resolve_left (mem_erase.mp w).1
    have q := (c.touch a).trans (card_le_card (inter_subset_inter Subset.rfl (vMono z')))
    rw [e,pc] at q
    omega
  exact t.avoid c (fun _ w => (mem_insert.mp (u w)).resolve_left (fun r => a (r ▸ w)))

end
end BES.Greedy
end
