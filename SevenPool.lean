module
public import SevenFive
@[expose] public section
namespace BES.Seven
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k : ℕ}

def pool (G : Fam α) := G.powerset.filter fun F => Box G F 5 ∧ ∀ p ∈ locks F, Safe G F p
def share (F K : Fam α) := if K ∈ centers F then 2*(locks F).card / (centers F).card else 0
def bonus (G K : Fam α) := ∑ F ∈ pool G, share F K
def income (G : Fam α) (ρ : Pay α) (K : Fam α) := (∑ p ∈ locks K, mid G ρ p) + bonus G K
def Friend (G K : Fam α) := ∃ T, Box G T 3 ∧ K ≠ T ∧ ¬ Disjoint K T
lemma pooled (a : Clean G) (f : Box G F 5) (g : Box G J 5)
    (s : Box G S 3) (h : S ⊆ F) (u : S ⊆ J) (n : F ≠ J) : F ∈ pool G := by
  have d : ¬ Disjoint F J := not_disjoint_iff_nonempty_inter.mpr (s.t.1.mono (subset_inter h u))
  have v := (Box.over a.a f g (by decide) d).2.1
  have l := card_lt_card (show F ⊂ F ∪ J from ⟨subset_union_left,fun w =>
    n (eq_of_subset_of_card_le (subset_union_right.trans w) (by rw [f.c,g.c])).symm⟩)
  have i := card_le_card (subset_inter h u)
  have c := card_union_add_card_inter F J
  have m := union_subset f.sub g.sub
  have := (a.ban _ m v).2
  rw [s.c] at i
  rw [f.c] at l
  rw [f.c,g.c] at c
  refine mem_filter.mpr ⟨mem_powerset.mpr f.sub,f,fun p x => ⟨_,⟨m,v,by omega⟩,subset_union_left,?_⟩⟩
  intro y
  have w : (F ∪ J) \ F ⊆ J := fun _ r =>
    (mem_union.mp (mem_sdiff.mp r).1).resolve_left (mem_sdiff.mp r).2
  exact n (eq_of_subset_of_card_le (forced a.a f g x (allMono w y) (by decide) d)
    (by rw [f.c,g.c]))

lemma secShare (a : Clean G) (s : Box G S 3) (d : Box G D 2)
    (dis : Disjoint S D) (x : p ∈ locks S) (y : p ∈ allP D) : 12 ≤ share (S ∪ D) S := by
  obtain ⟨e,l⟩ := secondary a s d dis x y
  simp [share,e]
  omega
lemma bonusTwo (a : Clean G) (s : Box G S 3) (x : p ∈ locks S) (y : q ∈ locks S)
    (n : p ≠ q) (h : p ∈ near G) (g : q ∈ near G) :
    24 ≤ bonus G S ∧ (Friend G S → 28 ≤ bonus G S) := by
  obtain ⟨D,d,ds,dp,f⟩ := nearExt a s x h
  obtain ⟨X,b,xs,xq,j⟩ := nearExt a s y g
  have ne : S ∪ D ≠ S ∪ X := by
    intro e
    have z : D ⊆ X := by
      intro r m
      exact (mem_union.mp (show r ∈ S ∪ X by rw [← e];exact mem_union_right _ m)).resolve_left
        (disjoint_left.mp ds.symm m)
    exact n (Box.only a.a s b xs (by decide) (lock x) (allMono z dp) (lock y) xq)
  have u := pooled a f j s subset_union_left subset_union_left ne
  have v := pooled a j f s subset_union_left subset_union_left ne.symm
  have l := secShare a s d ds x dp
  have r := secShare a s b xs y xq
  have sub : {S ∪ D,S ∪ X} ⊆ pool G := insert_subset_iff.mpr ⟨u,singleton_subset_iff.mpr v⟩
  constructor
  · have z := sum_le_sum_of_subset sub (f:=fun F => share F S)
    rw [sum_pair ne] at z
    unfold bonus
    omega
  rintro ⟨T,t,nst,nd⟩
  have w := triUnion a s t nst nd
  have diff : ∀ F, centers F = {S} → S ∪ T ≠ F := by
    rintro _ e rfl
    have m := center t (show T ⊆ S ∪ T from subset_union_right)
    rw [e,mem_singleton] at m
    exact nst m.symm
  have nd₁ := diff _ (secondary a s d ds x dp).1
  have nd₂ := diff _ (secondary a s b xs y xq).1
  have m := pooled a w f s subset_union_left subset_union_left nd₁
  have z := sum_le_sum_of_subset (insert_subset_iff.mpr ⟨m,sub⟩) (f:=fun F => share F S)
  rw [sum_insert (by simp [nd₁,nd₂]),sum_pair ne] at z
  have hs := center s (show S ⊆ S ∪ T from subset_union_left)
  have ht := center t (show T ⊆ S ∪ T from subset_union_right)
  have more := twoLocks a w hs ht nst
  have cost : 4 ≤ share (S ∪ T) S := by
    rw [share,ite_eq_left hs,twoCenters a w hs ht nst,card_pair nst]
    omega
  unfold bonus
  omega

lemma bonusOne (a : Clean G) (s : Box G S 3) (x : p ∈ locks S) (h : p ∈ near G)
    (g : Friend G S) : 12 ≤ bonus G S := by
  obtain ⟨D,d,ds,dp,f⟩ := nearExt a s x h
  obtain ⟨T,t,nst,nd⟩ := g
  have w := triUnion a s t nst nd
  have ne : S ∪ D ≠ S ∪ T := by
    intro e
    have m := center t (show T ⊆ S ∪ D by rw [e];exact subset_union_right)
    rw [(secondary a s d ds x dp).1,mem_singleton] at m
    exact nst m.symm
  exact (secShare a s d ds x dp).trans (single_le_sum (f:=fun F => share F S)
    (fun _ _ => Nat.zero_le _) (pooled a f w s subset_union_left subset_union_left ne))

lemma primaryIncome (a : Clean G) {ρ : Pay α} (fair : Fair ρ) (s : Box G S 3)
    (c : (locks S).card = 2) : 28 ≤ income G ρ S ∧ (Friend G S → 29 ≤ income G ρ S) := by
  have e : ∀ p ∈ locks S, p ∈ near G → Ext G S 5 := by
    intro p x h
    obtain ⟨_,_,_,_,f⟩ := nearExt a s x h
    exact ⟨_,f,subset_union_left⟩
  have v : Friend G S → Ext G S 5 := by
    rintro ⟨T,t,n,d⟩
    exact ⟨_,triUnion a s t n d,subset_union_left⟩
  unfold income
  by_cases ext : Ext G S 5
  · obtain ⟨p,q,n,eq⟩ := card_eq_two.mp c
    have x : p ∈ locks S := by simp [eq]
    have y : q ∈ locks S := by simp [eq]
    rw [eq,sum_pair n,midEq a s x,midEq a s y,price,price,ite_eq_left ext,ite_eq_left ext]
    split_ifs with h g
    · obtain ⟨l,r⟩ := bonusTwo a s x y n h g
      exact ⟨by omega,fun f => by have := r f;omega⟩
    · exact ⟨by omega,fun f => by have := bonusOne a s x h f;omega⟩
    · exact ⟨by omega,fun f => by have := bonusOne a s y (by assumption) f;omega⟩
    · exact ⟨by omega,fun _ => by omega⟩
  have z : ∀ p ∈ locks S, mid G ρ p = ρ S p := by
    intro p x
    rw [midEq a s x,price,ite_eq_right (mt (e p x) ext : p ∉ near G),ite_eq_right ext,ite_eq_left c]
  rw [sum_congr rfl z,fair _ c]
  exact ⟨by omega,fun f => (ext (v f)).elim⟩

end
end BES.Seven
end
