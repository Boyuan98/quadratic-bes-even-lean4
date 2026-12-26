module
public import RevisionGroups
@[expose] public section
/-!
The three-edge and five-edge families used in Section 7.
We give 29 to each uncovered tip of an isolated diamond or of a
three-edge component. A three-edge component has at most one further
pair. Its contribution is one, even when that pair is extendible elsewhere.
-/
namespace BES.Revision.RowOne
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open BES.Revision.Sparse
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α}
  {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}

def anchored (G S : Fam α) := ∃ R D, First G R D ∧ S = R ∪ D

lemma pairOfGaps (a : Clean G) (g : anchored G S) :
    Box G S 3 ∧ (locks S).card = 2 := by
  obtain ⟨_,_,h,rfl⟩ := g
  exact firstBox a h

lemma gapsOfThree (a : Clean G) (b : Box G S 3) :
    locks S = allP S \ near S := by
  ext p
  constructor
  · intro h
    refine mem_sdiff.mpr ⟨lock h,?_⟩
    intro y
    rcases nr.mp y with ⟨_,A,j,t,k,v⟩|⟨_,A,j,t,k,v⟩ <;>
      have u := card_le_card ((mem_filter.mp h).2 A j t v) <;> rw [b.c,k] at u <;> omega
  exact fun m => notNearLock a.a b (mem_sdiff.mp m).1 (mem_sdiff.mp m).2

lemma loneGap (a : Clean G) (d : Component G S) (c : S.card = 3) :
    (locks S).card ≤ 1 := by
  have b : Box G S 3 := ⟨d.sub,(compBound a d).2.2.1,c⟩
  have k := (compBound a d).2.2.2.2
  rw [c] at k
  rw [gapsOfThree a b,card_sdiff_of_subset (show near S ⊆ allP S from filter_subset _ _),
    b.count,show Nat.choose (3+2) 2 = 10 by decide]
  omega

lemma ordinary (a : Clean G) (d : Component G S) (c : S.card = 3) :
    ¬ anchored G S := fun y => by
  have := loneGap a d c
  rw [(pairOfGaps a y).2] at this
  omega

def chosen (G F : Fam α) : Prop :=
  ∃ S, anchored G S ∧ S ⊆ F ∧ ∃ J, Box G J 5 ∧ S ⊆ J ∧ F ≠ J

def usedFive (G : Fam α) := (pool G).filter (chosen G)

/-- The two five-edge sets may extend one primary in different
directions. All locks of the first then have a seven-edge extension. -/
lemma useFive (a : Clean G) (g : anchored G S) (f : Box G F 5) (j : Box G J 5)
    (s : Box G S 3) (h : S ⊆ F) (u : S ⊆ J) (n : F ≠ J) : F ∈ usedFive G :=
  mem_filter.mpr ⟨pooled a f j s h u n,S,g,h,J,j,u,n⟩

theorem fiveIff (a : Clean G) : F ∈ usedFive G ↔ Box G F 5 ∧ chosen G F := by
  constructor
  · intro m
    exact ⟨(mem_filter.mp (mem_filter.mp m).1).2.1,(mem_filter.mp m).2⟩
  rintro ⟨f,S,g,u,J,j,v,n⟩
  exact useFive a g f j (pairOfGaps a g).1 u v n

def smallPay (G : Fam α) (ρ : Pay α) (p : Finset α) : ℕ :=
  if anchored G (mark G p) then mid G ρ p
  else if Three G p (mark G p) ∧ Component G (mark G p) then 1 else 0

def longPay (G : Fam α) (p : Finset α) : ℕ :=
  if ∃ F ∈ usedFive G, p ∈ locks F then 2 else 0

def initial (G : Fam α) (ρ : Pay α) (p : Finset α) :=
  Seven.light G p + smallPay G ρ p + longPay G p

lemma atPrimary (a : Clean G) (g : anchored G S) (b : Box G S 3) (x : p ∈ locks S)
    {ρ : Pay α} : smallPay G ρ p = price G ρ S p := by
  rw [smallPay,ite_eq_left (show anchored G (mark G p) by rwa [markEq a b x]),midEq a b x]

lemma atThree (a : Clean G) (d : Component G S) (b : Box G S 3) (x : p ∈ locks S)
    {ρ : Pay α} : smallPay G ρ p = 1 := by
  rw [smallPay,markEq a b x,ite_eq_right (ordinary a d b.c),
    ite_eq_left (show Three G p S ∧ Component G S from ⟨⟨b,x⟩,d⟩)]

theorem dominated (a : Clean G) (ρ : Pay α) (p : Finset α) :
    initial G ρ p ≤ score G ρ p := by
  have low : smallPay G ρ p ≤ mid G ρ p := by
    unfold smallPay
    split
    · exact le_rfl
    split
    next h =>
      obtain ⟨⟨b,x⟩,d⟩ := h
      have n := loneGap a d b.c
      have u : mid G ρ p = price G ρ (mark G p) p := midEq a b x
      rw [u,price,ite_eq_right (show (locks (mark G p)).card ≠ 2 by omega)]
      split_ifs <;> omega
    exact Nat.zero_le _
  have high : longPay G p ≤ far G p := by
    unfold longPay
    split
    next h =>
      obtain ⟨F,m,x⟩ := h
      obtain ⟨_,f,u⟩ := mem_filter.mp (mem_filter.mp m).1
      rw [Seven.far,ite_eq_left (show Long G p from ⟨F,f,x,u p x⟩)]
    exact Nat.zero_le _
  exact Nat.add_le_add (Nat.add_le_add_left low _) high

def selectedBonus (G S : Fam α) := ∑ F ∈ usedFive G, share F S
def receipts (G : Fam α) (ρ : Pay α) (S : Fam α) :=
  (∑ p ∈ locks S, smallPay G ρ p) + selectedBonus G S

lemma twoFilled (a : Clean G) (g₀ : anchored G S) (s : Box G S 3) (x : p ∈ locks S) (y : q ∈ locks S)
    (n : p ≠ q) (h : p ∈ near G) (g : q ∈ near G) :
    24 ≤ selectedBonus G S ∧ (Friend G S → 28 ≤ selectedBonus G S) := by
  obtain ⟨D,d,ds,dp,f⟩ := nearExt a s x h
  obtain ⟨X,b,xs,xq,j⟩ := nearExt a s y g
  have ne : S ∪ D ≠ S ∪ X := by
    intro e
    have z : D ⊆ X := by
      intro r m
      exact (mem_union.mp (show r ∈ S ∪ X by rw [← e];exact mem_union_right _ m)).resolve_left
        (disjoint_left.mp ds.symm m)
    exact n (Box.only a.a s b xs (by decide) (lock x) (allMono z dp) (lock y) xq)
  have u := useFive a g₀ f j s subset_union_left subset_union_left ne
  have v := useFive a g₀ j f s subset_union_left subset_union_left ne.symm
  have l := secShare a s d ds x dp
  have r := secShare a s b xs y xq
  have sub : {S ∪ D,S ∪ X} ⊆ usedFive G := insert_subset_iff.mpr ⟨u,singleton_subset_iff.mpr v⟩
  constructor
  · have z := sum_le_sum_of_subset sub (f:=fun F => share F S)
    rw [sum_pair ne] at z
    unfold selectedBonus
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
  have m := useFive a g₀ w f s subset_union_left subset_union_left nd₁
  have z := sum_le_sum_of_subset (insert_subset_iff.mpr ⟨m,sub⟩) (f:=fun F => share F S)
  rw [sum_insert (by simp [nd₁,nd₂]),sum_pair ne] at z
  have hs := center s (show S ⊆ S ∪ T from subset_union_left)
  have ht := center t (show T ⊆ S ∪ T from subset_union_right)
  have more := twoLocks a w hs ht nst
  have cost : 4 ≤ share (S ∪ T) S := by
    rw [share,ite_eq_left hs,twoCenters a w hs ht nst,card_pair nst]
    omega
  unfold selectedBonus
  omega

lemma oneFilled (a : Clean G) (g₀ : anchored G S) (s : Box G S 3) (x : p ∈ locks S) (h : p ∈ near G)
    (g : Friend G S) : 12 ≤ selectedBonus G S := by
  obtain ⟨D,d,ds,dp,f⟩ := nearExt a s x h
  obtain ⟨T,t,nst,nd⟩ := g
  have w := triUnion a s t nst nd
  have ne : S ∪ D ≠ S ∪ T := by
    intro e
    have m := center t (show T ⊆ S ∪ D by rw [e];exact subset_union_right)
    rw [(secondary a s d ds x dp).1,mem_singleton] at m
    exact nst m.symm
  exact (secShare a s d ds x dp).trans (single_le_sum (f:=fun F => share F S)
    (fun _ _ => Nat.zero_le _) (useFive a g₀ f w s subset_union_left subset_union_left ne))

lemma payPrimary (a : Clean G) {ρ : Pay α} (fair : Fair ρ) (g₀ : anchored G S) (s : Box G S 3)
    (c : (locks S).card = 2) : 28 ≤ receipts G ρ S ∧ (Friend G S → 29 ≤ receipts G ρ S) := by
  have e : ∀ p ∈ locks S, p ∈ near G → Ext G S 5 := by
    intro p x h
    obtain ⟨_,_,_,_,f⟩ := nearExt a s x h
    exact ⟨_,f,subset_union_left⟩
  have v : Friend G S → Ext G S 5 := by
    rintro ⟨T,t,n,d⟩
    exact ⟨_,triUnion a s t n d,subset_union_left⟩
  unfold receipts
  by_cases ext : Ext G S 5
  · obtain ⟨p,q,n,eq⟩ := card_eq_two.mp c
    have x : p ∈ locks S := by simp [eq]
    have y : q ∈ locks S := by simp [eq]
    rw [eq,sum_pair n,atPrimary a g₀ s x,atPrimary a g₀ s y,price,price,ite_eq_left ext,ite_eq_left ext]
    split_ifs with h g
    · obtain ⟨l,r⟩ := twoFilled a g₀ s x y n h g
      exact ⟨by omega,fun f => by have := r f;omega⟩
    · exact ⟨by omega,fun f => by have := oneFilled a g₀ s x h f;omega⟩
    · exact ⟨by omega,fun f => by have := oneFilled a g₀ s y (by assumption) f;omega⟩
    · exact ⟨by omega,fun _ => by omega⟩
  have z : ∀ p ∈ locks S, smallPay G ρ p = ρ S p := by
    intro p x
    rw [atPrimary a g₀ s x,price,ite_eq_right (mt (e p x) ext : p ∉ near G),ite_eq_right ext,ite_eq_left c]
  rw [sum_congr rfl z,fair _ c]
  exact ⟨by omega,fun f => (ext (v f)).elim⟩

end
end BES.Revision.RowOne
end
