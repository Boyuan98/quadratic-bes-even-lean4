module
public import GreedyBase
@[expose] public section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}

lemma vSplit (H : Board ι r k j) (u : A ⊆ C) :
    (H.v A).card + (H.v C \ H.v A).card = (H.v C).card :=
  Nat.add_comm _ _ |>.trans (card_sdiff_add_card_eq_card (vMono u))

lemma Board.Crit.grow (c : H.Crit C) (s : A ⊂ C) (g : 2 ≤ A.card) :
    (H.v C \ H.v A).card < r*(C \ A).card := by
  have a := c.proper _ s g
  have y := c.eq
  have z := vSplit H s.1
  have t := congrArg (r * ·) (card_sdiff_add_card_eq_card s.1)
  rw [mul_add] at t
  omega

lemma Board.Crit.cut (c : H.Crit C) (m : x ∈ C) :
    (H.v C \ H.pt x).card = r*(C.erase x).card := by
  have u := vMem (H:=H) m
  have l := card_sdiff_add_card_eq_card u
  have y := c.eq
  have z := H.ar x
  have t := congrArg (r * ·) (card_erase_add_one m)
  rw [mul_add,mul_one] at t
  omega

lemma Board.Crit.touch (c : H.Crit C) (m : x ∈ C) :
    3 ≤ (H.pt x ∩ H.v (C.erase x)).card := by
  have l := card_erase_add_one m
  have z := c.low
  have p := c.proper _ (erase_ssubset m) (by omega)
  have t := congrArg (r * ·) l
  rw [mul_add,mul_one] at t
  have w := card_union_add_card_inter (H.pt x) (H.v (C.erase x))
  rw [← vIns,insert_erase m,H.ar,c.eq] at w
  omega

lemma Board.Crit.pair (c : H.Crit C) (u : x ∈ C) (v : y ∈ C) (ne : x ≠ y) :
    (H.pt x ∩ H.pt y).card ≤ 1 := by
  have s : ({x,y} : Finset ι) ⊆ C := insert_subset u (singleton_subset_iff.mpr v)
  have l := card_pair ne
  have t := c.low
  have p := c.proper _ ⟨s,fun h => by have := card_le_card h;omega⟩ l.ge
  rw [vIns,vOne,l] at p
  have w := card_union_add_card_inter (H.pt x) (H.pt y)
  rw [H.ar,H.ar] at w
  omega

lemma Board.Crit.essential (c : H.Crit C) (m : x ∈ C)
    (h : B ⊆ C.erase x) (n : B.Nonempty) :
    r*B.card ≤ (H.v B \ H.pt x).card ∧
    ((H.v B \ H.pt x).card ≤ r*B.card → B = C.erase x) := by
  have nx : x ∉ B := fun y => notMem_erase x C (h y)
  have t : insert x B ⊆ C := insert_subset m (h.trans (erase_subset _ _))
  have b := card_insert_of_notMem nx
  have z := card_pos.mpr n
  have a : H.v (insert x B) \ H.pt x = H.v B \ H.pt x := by
    rw [vIns];ext;simp
  have w := card_sdiff_add_card_eq_card (show H.pt x ⊆ H.v (insert x B) from vMem (mem_insert_self _ _))
  rw [a,H.ar] at w
  by_cases s : C ⊆ insert x B
  · have e := Subset.antisymm t s
    have g := c.cut m
    rw [← e,a,erase_insert nx] at g
    rw [← e,erase_insert nx,g]
    simp
  have p := c.proper _ ⟨t,s⟩ (by omega)
  rw [b,mul_add,mul_one] at p
  omega

/-- A rooted extension uses new vertices except along its root. -/
def Board.Fresh (H : Board ι r k j) (S C : Finset ι) (x : ι) :=
  Disjoint (H.v C \ H.pt x) (H.v S)

lemma Board.Fresh.meet (h : H.Fresh S C x) (u : y ∈ C) (v : i ∈ S) :
    H.pt y ∩ H.pt i ⊆ H.pt x := by
  intro a m
  obtain ⟨m₁,m₂⟩ := mem_inter.mp m
  by_contra b
  exact disjoint_left.mp h (mem_sdiff.mpr ⟨vMem u m₁,b⟩) (vMem v m₂)

lemma Board.Fresh.one (h : H.Fresh S C x) (c : H.Crit C) (m : x ∈ C)
    (u : y ∈ C.erase x) :
    (H.pt y ∩ H.v S).card ≤ 1 := by
  obtain ⟨ne,v⟩ := mem_erase.mp u
  apply le_trans _ (c.pair v m ne)
  apply card_le_card
  intro a z
  obtain ⟨j,t,w⟩ := mem_biUnion.mp (mem_inter.mp z).2
  exact mem_inter.mpr ⟨(mem_inter.mp z).1,h.meet v t (mem_inter.mpr ⟨(mem_inter.mp z).1,w⟩)⟩

lemma Board.Fresh.sep (h : H.Fresh S C x) (c : H.Crit C) (m : x ∈ C) :
    Disjoint (C.erase x) S := by
  refine disjoint_left.mpr (fun i t y => ?_)
  have z := h.one c m t
  rw [inter_eq_left.mpr (vMem y),H.ar] at z
  omega

lemma Board.Fresh.charge (h : H.Fresh S C x) (c : H.Crit C) (m : x ∈ C)
    (u : y ∈ C.erase x) : Disjoint (H.pay y) (H.paid S) := by
  apply disjoint_left.mpr
  intro p a b
  obtain ⟨v,w⟩ := pairInfo b
  have t := card_le_card (subset_inter (mem_powersetCard.mp (H.inside _ a)).1 v)
  have e := h.one c m u
  omega

end
end BES.Greedy
end
