module
public import SixPack
public import External
@[expose] public section
namespace BES.Six
open Finset Block Chains Reserve TypeA TypeB Incidence Growth GlobalCount Charge LinkCount
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}
variable {C I L : Finset (Fam α)} {M P U Z H E : Fam α}
open External
variable {m n i j r d : ℕ} {b : Pack α} {D₁ D₂ : Finset (Pack α)}
variable {w : Finset α → Fam α}
def bin (w : Finset α → Fam α) (P : Fam α) (j : ℕ) := P.filter (fun p => (w p).card = j)

omit [DecidableEq α] in
lemma takeBin (h : i ≤ (bin w P j).card) :
    ∃ L ⊆ P, (∀ p ∈ L, (w p).card = j) ∧ ∑ p ∈ L, (w p).card = i*j := by
  obtain ⟨L,l,c⟩ := exists_subset_card_eq h
  have e := fun p m => (mem_filter.mp (l (show p ∈ L from m))).2
  exact ⟨L,l.trans (filter_subset _ _),e,by rw [sum_congr rfl e,sum_const,c,smul_eq_mul]⟩

lemma ban (o : Outside k d H B G) (h : ∀ p ∈ P, OnPair B G p (w p))
    (l : ∀ p ∈ P, (w p).card < d) {x y z t : ℕ}
    (a : x ≤ (bin w P 1).card) (b : y ≤ (bin w P 2).card)
    (c : z ≤ (bin w P 3).card) (f : t ≤ (bin w P 4).card) : x+2*y+3*z+4*t ≠ d := by
  obtain ⟨A,u,i,e⟩ := takeBin a
  obtain ⟨C,v,j,g⟩ := takeBin b
  obtain ⟨D,s,m,q⟩ := takeBin c
  obtain ⟨E,r,n,w'⟩ := takeBin f
  have ac : Disjoint A C := disjoint_left.mpr fun p a b => by have := i p a;have := j p b;omega
  have ad : Disjoint (A ∪ C) D := by
    apply disjoint_left.mpr
    intro p x y
    have := m p y
    rcases mem_union.mp x with h|h
    · have := i p h;omega
    · have := j p h;omega
  have ae : Disjoint (A ∪ C ∪ D) E := by
    apply disjoint_left.mpr
    intro p x y
    have := n p y
    rcases mem_union.mp x with h|h
    · rcases mem_union.mp h with b|b
      · have := i p b;omega
      · have := j p b;omega
    · have := m p h;omega
  have sub := union_subset (union_subset (union_subset u v) s) r
  have no := claim92 o _ w (fun p k => h p (sub k)) (fun p k => l p (sub k))
  rw [sum_union ae,sum_union ad,sum_union ac,e,g,q,w'] at no
  omega

lemma bins (h : ∀ p ∈ P, OnPair B G p (w p)) (l : ∀ p ∈ P, (w p).card ≤ 4) :
    P.card ≤ (bin w P 1).card+(bin w P 2).card+(bin w P 3).card+(bin w P 4).card := by
  have s : P ⊆ bin w P 1 ∪ bin w P 2 ∪ bin w P 3 ∪ bin w P 4 := by
    intro p m
    have := card_pos.mpr (h p m).tight.1
    have := l p m
    simp only [bin,mem_union,mem_filter,m,true_and]
    omega
  exact (card_le_card s).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))

lemma boundShort (o : Outside k d H B G) (kind : d=6 ∨ d=12)
    (inc : P ⊆ allP B) (s : P ⊆ pairs G (if d=6 then 3 else 4)) : P.card < d := by
  have get : ∀ p ∈ P, ∃ W, OnPair B G p W ∧ W.card ≤ (if d=6 then 3 else 4) := by
    intro p v
    obtain ⟨j,l,c,W,u,t,r,i⟩ := memPairs.mp (s v)
    exact ⟨W,⟨c,(mem_powersetCard.mp (inc v)).1,u,t,i⟩,by omega⟩
  choose! w h l using get
  have all := bins h (fun p m => by have := l p m;split_ifs at * <;> omega)
  have lt : ∀ p ∈ P, (w p).card < d := by
    intro p m
    have := l p m
    split_ifs at * <;> omega
  rcases kind with rfl|rfl
  · have zero : (bin w P 4).card = 0 := by
      by_contra! ne
      obtain ⟨p,m⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
      obtain ⟨u,y⟩ := mem_filter.mp m
      have z := l p u
      simp at z
      omega
    have h0 : (bin w P 1).card < 6 := by
      by_contra! bad
      exact ban o h lt (by omega : 6 ≤ _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) rfl
    have h1 : (bin w P 2).card < 3 := by
      by_contra! bad
      exact ban o h lt (Nat.zero_le _) (by omega : 3 ≤ _) (Nat.zero_le _) (Nat.zero_le _) rfl
    have h2 : (bin w P 3).card < 2 := by
      by_contra! bad
      exact ban o h lt (Nat.zero_le _) (Nat.zero_le _) (by omega : 2 ≤ _) (Nat.zero_le _) rfl
    have h3 : (bin w P 1).card < 3 ∨ (bin w P 3).card < 1 := by
      by_contra! bad
      exact ban o h lt (by omega : 3 ≤ _) (Nat.zero_le _) (by omega : 1 ≤ _) (Nat.zero_le _) rfl
    have h4 : (bin w P 1).card < 4 ∨ (bin w P 2).card < 1 := by
      by_contra! bad
      exact ban o h lt (by omega : 4 ≤ _) (by omega : 1 ≤ _) (Nat.zero_le _) (Nat.zero_le _) rfl
    have h5 : (bin w P 1).card < 2 ∨ (bin w P 2).card < 2 := by
      by_contra! bad
      exact ban o h lt (by omega : 2 ≤ _) (by omega : 2 ≤ _) (Nat.zero_le _) (Nat.zero_le _) rfl
    have h6 : (bin w P 1).card < 1 ∨ (bin w P 2).card < 1 ∨ (bin w P 3).card < 1 := by
      by_contra! bad
      exact ban o h lt (by omega : 1 ≤ _) (by omega : 1 ≤ _) (by omega : 1 ≤ _) (Nat.zero_le _) rfl
    omega
  · have _eq : 12 = (12:ℕ) := rfl
    have h0 : (bin w P 2).card < 6 := by
      by_contra! bad
      exact ban o h lt (Nat.zero_le _) (by omega : 6 ≤ _) (Nat.zero_le _) (Nat.zero_le _) rfl
    have h1 : (bin w P 3).card < 4 := by
      by_contra! bad
      exact ban o h lt (Nat.zero_le _) (Nat.zero_le _) (by omega : 4 ≤ _) (Nat.zero_le _) rfl
    have h2 : (bin w P 4).card < 3 := by
      by_contra! bad
      exact ban o h lt (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (by omega : 3 ≤ _) rfl
    have h3 : (bin w P 1).card < 3 ∨ (bin w P 2).card < 1 ∨ (bin w P 3).card < 1 ∨ (bin w P 4).card < 1 := by
      by_contra! bad
      exact ban o h lt (by omega : 3 ≤ _) (by omega : 1 ≤ _) (by omega : 1 ≤ _) (by omega : 1 ≤ _) rfl
    have h4 : (bin w P 1).card < 6 ∨ (bin w P 2).card < 3 := by
      by_contra! bad
      exact ban o h lt (by omega : 6 ≤ _) (by omega : 3 ≤ _) (Nat.zero_le _) (Nat.zero_le _) rfl
    have h5 : (bin w P 1).card < 8 ∨ (bin w P 4).card < 1 := by
      by_contra! bad
      exact ban o h lt (by omega : 8 ≤ _) (Nat.zero_le _) (Nat.zero_le _) (by omega : 1 ≤ _) rfl
    have h6 : (bin w P 1).card < 6 ∨ (bin w P 3).card < 2 := by
      by_contra! bad
      exact ban o h lt (by omega : 6 ≤ _) (Nat.zero_le _) (by omega : 2 ≤ _) (Nat.zero_le _) rfl
    have h7 : (bin w P 1).card < 2 ∨ (bin w P 2).card < 2 ∨ (bin w P 3).card < 2 := by
      by_contra! bad
      exact ban o h lt (by omega : 2 ≤ _) (by omega : 2 ≤ _) (by omega : 2 ≤ _) (Nat.zero_le _) rfl
    have h8 : (bin w P 1).card < 9 ∨ (bin w P 3).card < 1 := by
      by_contra! bad
      exact ban o h lt (by omega : 9 ≤ _) (Nat.zero_le _) (by omega : 1 ≤ _) (Nat.zero_le _) rfl
    have h9 : (bin w P 1).card < 10 ∨ (bin w P 2).card < 1 := by
      by_contra! bad
      exact ban o h lt (by omega : 10 ≤ _) (by omega : 1 ≤ _) (Nat.zero_le _) (Nat.zero_le _) rfl
    have h10 : (bin w P 1).card < 12 := by
      by_contra! bad
      exact ban o h lt (by omega : 12 ≤ _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) rfl
    have h11 : (bin w P 1).card < 4 ∨ (bin w P 4).card < 2 := by
      by_contra! bad
      exact ban o h lt (by omega : 4 ≤ _) (Nat.zero_le _) (Nat.zero_le _) (by omega : 2 ≤ _) rfl
    omega

end BES.Six
end
