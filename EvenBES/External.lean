module
public import Lemma82
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace BES.External
open Finset
variable {α : Type} [DecidableEq α] {H B R J T : Fam α} {d k : ℕ} {p q : Finset α}
open scoped Classical

-- In §9 one has |B| = da and k = dm, a < m. Only the slack matters.
structure Outside (k d : ℕ) (H B R : Fam α) : Prop where
  adm : Adm k H
  block : B ⊆ H
  rest : R ⊆ H
  tight : Tight B
  sep : Disjoint B R
  slack : B.card + d ≤ k
  excluded : ∀ X ⊆ R, X.card = d → d < (V X \ V B).card

structure OnPair (B R : Fam α) (p : Finset α) (J : Fam α) : Prop where
  pc : p.card = 2
  inside : p ⊆ V B
  sub : J ⊆ R
  tight : Tight J
  covers : p ⊆ V J

lemma interface (o : Outside k d H B R) (w : OnPair B R p J) (l : J.card < d) :
    V J ∩ V B = p ∧ (V J \ V B).card = J.card := by
  have u := subset_inter w.covers w.inside
  have le := card_le_card u
  have pc := w.pc
  have s := o.slack
  have c := (glue o.adm (w.sub.trans o.rest) o.block w.tight o.tight
    (Disjoint.mono_left w.sub o.sep.symm) (by omega) (by omega)).2.2
  exact ⟨(eq_of_subset_of_card_le u (by omega)).symm,by rw [card_sdiff,inter_comm,c,w.tight.2]; omega⟩

lemma disjoint (o : Outside k d H B R) (w : OnPair B R p J) (v : OnPair B R q T)
    (ne : p ≠ q) (l : J.card + T.card ≤ d) : Disjoint J T := by
  have s := o.slack
  exact separate o.adm o.block (w.sub.trans o.rest) (v.sub.trans o.rest)
    o.tight w.tight v.tight (Disjoint.mono_right w.sub o.sep)
    (Disjoint.mono_right v.sub o.sep) (by omega) w.pc v.pc ne w.covers w.inside v.covers v.inside

theorem claim92 (o : Outside k d H B R) (I : Fam α) (W : Finset α → Fam α)
    (onp : ∀ p ∈ I, OnPair B R p (W p)) (lt : ∀ p ∈ I, (W p).card < d) :
    ∑ p ∈ I, (W p).card ≠ d := by
  intro eq
  have pair : (I : Set (Finset α)).PairwiseDisjoint W := by
    intro p hp q hq ne
    have sub : ({p,q} : Fam α) ⊆ I := by
      intro z hz; simp at hz; grind
    have l := Finset.sum_le_sum_of_subset sub (f := fun x => (W x).card)
    rw [sum_pair ne,eq] at l
    exact disjoint o (onp p hp) (onp q hq) ne l
  have sub : I.biUnion W ⊆ R := biUnion_subset.mpr fun p hp => (onp p hp).sub
  have size : (I.biUnion W).card = d := (card_biUnion pair).trans eq
  have inc : V (I.biUnion W) \ V B ⊆ I.biUnion (fun p => V (W p) \ V B) := by
    intro x hx
    obtain ⟨h,n⟩ := mem_sdiff.mp hx
    obtain ⟨e,he,m⟩ := mem_biUnion.mp h
    obtain ⟨p,hp,r⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨p,hp,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e,r,m⟩,n⟩⟩
  apply (o.excluded _ sub size).not_ge
  refine (card_le_card inc).trans (card_biUnion_le.trans ?_)
  rw [← eq]
  exact le_of_eq (sum_congr rfl fun p hp => (interface o (onp p hp) (lt p hp)).2)

noncomputable def hit (B R : Fam α) (j : ℕ) :=
  (V B).powersetCard 2 |>.filter (fun p => Witness R p j)

theorem hitBound (o : Outside k d H B R) {j r : ℕ} (hj : j < d) (h : r*j = d) :
    (hit B R j).card < r := by
  by_contra! bad
  obtain ⟨I,sub,c⟩ := exists_subset_card_eq bad
  have ex : ∀ p ∈ I, ∃ J, OnPair B R p J ∧ J.card = j := by
    intro p hp
    obtain ⟨m,pc,J,u,t,e,v⟩ := mem_filter.mp (sub hp)
    exact ⟨J,⟨pc,(mem_powersetCard.mp m).1,u,t,v⟩,e⟩
  choose! W onp size using ex
  apply claim92 o I W onp (fun p hp => (size p hp).trans_lt hj)
  rw [sum_congr rfl size,sum_const,c]; exact h

theorem local94 (o : Outside k 12 H B R) (I : Fam α)
    (h : ∀ p ∈ I, p ⊆ V B ∧ (Witness R p 1 ∨ Witness R p 2 ∨ Witness R p 3 ∨
      Witness R p 4 ∨ Witness R p 6)) : I.card ≤ 22 := by
  have inc : I ⊆ hit B R 1 ∪ hit B R 2 ∪ hit B R 3 ∪ hit B R 4 ∪ hit B R 6 := by
    intro p hp
    obtain ⟨m,w⟩ := h p hp
    have aux : ∀ j, Witness R p j → p ∈ hit B R j :=
      fun j y => mem_filter.mpr ⟨mem_powersetCard.mpr ⟨m,y.1⟩,y⟩
    simp only [mem_union]
    rcases w with x|x|x|x|x
    · exact .inl (.inl (.inl (.inl (aux 1 x))))
    · exact .inl (.inl (.inl (.inr (aux 2 x))))
    · exact .inl (.inl (.inr (aux 3 x)))
    · exact .inl (.inr (aux 4 x))
    · exact .inr (aux 6 x)
  have a := hitBound o (j:=1) (r:=12) (by decide) rfl
  have b := hitBound o (j:=2) (r:=6) (by decide) rfl
  have c := hitBound o (j:=3) (r:=4) (by decide) rfl
  have e := hitBound o (j:=4) (r:=3) (by decide) rfl
  have f := hitBound o (j:=6) (r:=2) (by decide) rfl
  have u := card_union_le (hit B R 1) (hit B R 2)
  have v := card_union_le (hit B R 1 ∪ hit B R 2) (hit B R 3)
  have w := card_union_le (hit B R 1 ∪ hit B R 2 ∪ hit B R 3) (hit B R 4)
  have z := card_union_le (hit B R 1 ∪ hit B R 2 ∪ hit B R 3 ∪ hit B R 4) (hit B R 6)
  have l := card_le_card inc
  omega
#print axioms interface
#print axioms disjoint
#print axioms claim92
#print axioms hitBound
#print axioms local94
end BES.External
end
