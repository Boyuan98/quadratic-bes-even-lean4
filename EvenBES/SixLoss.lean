module
public import SixArea
@[expose] public section
namespace BES.Six
open Finset Block Chains Reserve TypeA TypeB Incidence Growth GlobalCount Charge LinkCount
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}
variable {C I L : Finset (Fam α)} {M P U Z H E : Fam α}
open External
variable {m n i j r d : ℕ} {b : Pack α} {D₁ D₂ : Finset (Pack α)}

lemma jam (o : Outside k 6 H B G) (inc : P ⊆ allP B) (s : P ⊆ near G)
    (out : p ∉ P) (v : p ∈ allP B) (h : Witness G p 4) : P.card ≤ 1 := by
  have get : ∀ q ∈ insert p P, ∃ W, OnPair B G q W ∧
      (if q=p then W.card = 4 else W.card ≤ 2) := by
    intro q m
    by_cases e : q=p
    · subst q
      obtain ⟨pc,X,u,t,c,w⟩ := h
      exact ⟨X,⟨pc,(mem_powersetCard.mp v).1,u,t,w⟩,by simp [c]⟩
    have i := (mem_insert.mp m).resolve_left e
    have l := (mem_powersetCard.mp (inc i)).1
    rcases nr.mp (s i) with ⟨pc,X,u,t,c,w⟩|⟨pc,X,u,t,c,w⟩ <;>
      exact ⟨X,⟨pc,l,u,t,w⟩,by simp [e,c]⟩
  choose! w data using get
  have onp := fun q m => (data q m).1
  have lt : ∀ q ∈ insert p P, (w q).card < 6 := by
    intro q i
    have z := (data q i).2
    split at z <;> omega
  have c : (w p).card = 4 := by simpa using (data p (mem_insert_self _ _)).2
  have four := card_pos.mpr (show (bin w (insert p P) 4).Nonempty from
    ⟨p,mem_filter.mpr ⟨mem_insert_self _ _,c⟩⟩)
  have one : P ⊆ bin w (insert p P) 1 := by
    intro q i
    have m : q ∈ insert p P := mem_insert_of_mem i
    have z := (data q m).2
    rw [ite_eq_right (show q ≠ p from fun e => out (e ▸ i))] at z
    have y := card_pos.mpr (onp q m).tight.1
    by_contra bad
    have two := card_pos.mpr (show (bin w (insert p P) 2).Nonempty from
      ⟨q,mem_filter.mpr ⟨m,by
        have : (w q).card ≠ 1 := fun e => bad (mem_filter.mpr ⟨m,e⟩)
        omega⟩⟩)
    exact ban o onp lt (Nat.zero_le _) (by omega : 1 ≤ _) (Nat.zero_le _) (by omega : 1 ≤ _) rfl
  have l := card_le_card one
  by_contra! bad
  exact ban o onp lt (by omega : 2 ≤ _) (Nat.zero_le _) (Nat.zero_le _) (by omega : 1 ≤ _) rfl

lemma nearOrThree (s : p ∈ pairs G 3) (v : p ∉ near G) : Witness G p 3 := by
  obtain ⟨i,l,c,X,x,t,e,w⟩ := memPairs.mp s
  have y : 2 < i := by
    by_contra! n
    exact v (toNear x t (by omega) c w)
  exact ⟨c,X,x,t,by omega,w⟩

theorem loss (a : Adm (6*m) H) (h : Best m H b) (s : G ⊆ H \ b.B)
    (u : P ⊆ region b) (v : T ⊆ region b) (i : J ⊆ region b)
    (inc : P ⊆ T) (d : Disjoint P J)
    (ns : P ⊆ near (H \ b.B)) (tr : ∀ p ∈ T, p ∉ P → Witness (H \ b.B) p 3)
    (mk : ∀ p ∈ J, Nested G p) :
    66*b.a + toll m + (3*P.card + T.card + J.card) ≤ 4*(region b).card := by
  have o := outsideMax a h
  have sub := regionSub h
  have tri : T ⊆ pairs (H \ b.B) 3 := by
    intro p y
    by_cases z : p ∈ P
    · exact near3 (ns z)
    exact memPairs.mpr ⟨3,le_rfl,tr p y z⟩
  have four : J ⊆ pairs (H \ b.B) 4 := fun p y =>
    monoPairs s le_rfl (memPairs.mpr ⟨4,le_rfl,(mk p y).four⟩)
  have pos := areaLower h
  have pt := card_le_card inc
  have jc := card_le_card i
  unfold toll
  split
  · rename_i e
    rw [ite_eq_left e] at o
    have l := boundShort o (.inr rfl) ((union_subset v i).trans sub)
      (show T ∪ J ⊆ pairs (H \ b.B) (if 12=6 then 3 else 4) from
        union_subset (tri.trans (monoPairs Subset.rfl (by decide))) four)
    have r := card_le_card (union_subset_union inc (Subset.refl J))
    rw [card_union_of_disjoint d] at r
    have := card_le_card (show T ⊆ T ∪ J from subset_union_left)
    have := h.exc e
    omega
  rename_i ne
  rw [ite_eq_right ne] at o
  have short := boundShort o (.inl rfl) (v.trans sub) tri
  have bound : 3*P.card + T.card + J.card ≤ 20 ∨ 3*P.card + T.card ≤ 5 := by
    rcases J.eq_empty_or_nonempty with rfl|⟨p,x⟩
    · left;rw [card_empty];omega
    have sm := jam o (u.trans sub) ns (fun y => disjoint_left.mp d y x) (sub (i x))
      (show Witness (H \ b.B) p 4 from by
        obtain ⟨pc,W,w,t,c,y⟩ := (mk p x).four
        exact ⟨pc,W,w.trans s,t,c,y⟩)
    have y : T \ P ⊆ hit b.B (H \ b.B) 3 := by
      intro q m
      obtain ⟨m,n⟩ := mem_sdiff.mp m
      exact mem_filter.mpr ⟨sub (v m),tr q m n⟩
    have := (card_le_card y).trans_lt (hitBound o (j:=3) (r:=2) (by decide) rfl)
    have := card_sdiff_add_card_eq_card inc
    right; omega
  by_cases e : b.a=2
  · have := ten a h e s (i.trans sub) mk
    have := forty a h e
    omega
  have := areaEnough h e
  omega
#print axioms loss
end BES.Six
end
