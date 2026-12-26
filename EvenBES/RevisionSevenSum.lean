module
public import RevisionSevenSets
@[expose] public section
/-!
The count in Section 7 for the restricted choice of long pairs.
This uses the disjoint incidence sums from SevenGroup and SevenSum.
-/
namespace BES.Revision.RowOne
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open BES.Revision.Sparse
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α}
  {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}

lemma oneComponent (a : Clean G) {ρ : Pay α} (fair : Fair ρ) (d : Component G D) :
    92*D.card + (if D.card = 1 then 1 else 0) ≤ 31*(shadow D).card + 29*(raw G D).card +
      (∑ K ∈ grants G D, receipts G ρ K) + (roots G D).card := by
  obtain ⟨lo,hi,t,shc,nc⟩ := compBound a d
  have inc : near D ⊆ shadow G ∩ near D ∪ raw G D := by
    intro p h
    by_cases x : p ∈ shadow G
    · exact mem_union_left _ (mem_inter.mpr ⟨x,h⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨h,x⟩)
  have l := (card_le_card inc).trans (card_union_le _ _)
  split
  · omega
  next n =>
    by_cases c : D.card = 2
    · rcases Ten.Model.rawOrFirst a d c with ⟨R,g⟩|y
      · have s := (firstBox a g).1
        have k : R ∪ D ∈ grants G D := mem_filter.mpr ⟨center s s.sub,subset_union_right,c.ge⟩
        have b : anchored G (R ∪ D) := ⟨_,_,g,rfl⟩
        obtain ⟨u,v⟩ := payPrimary a fair b s (firstBox a g).2
        have := single_le_sum (f:=receipts G ρ) (fun _ _ => Nat.zero_le _) k
        by_cases t : Friend G (R ∪ D)
        · have := v t;omega
        have j : R ∈ roots G D :=
          mem_filter.mpr ⟨branchMem.mpr g.1.1,g.1.2,_,k,subset_union_left,t⟩
        have := card_pos.mpr (show (roots G D).Nonempty from ⟨R,j⟩)
        omega
      have := card_pos.mpr y
      omega
    have e : D.card = 3 := by omega
    have b : Box G D 3 := ⟨d.sub,t,e⟩
    have := card_le_card (missing a d e)
    by_cases h : 3 ≤ (raw G D).card
    · omega
    have z := b.count
    rw [show Nat.choose (3+2) 2 = 10 by decide] at z
    obtain ⟨p,x,y⟩ := exists_mem_notMem_of_card_lt_card (show (near D).card < (allP D).card by omega)
    have u := notNearLock a.a b x y
    have pay : 1 ≤ smallPay G ρ p := (atThree a d b u).ge
    have i := single_le_sum (f:=smallPay G ρ) (fun _ _ => Nat.zero_le _) u
    have j : D ∈ grants G D := mem_filter.mpr ⟨center b d.sub,Subset.rfl,by omega⟩
    have r := single_le_sum (f:=receipts G ρ) (fun _ _ => Nat.zero_le _) j
    unfold receipts at r
    unfold receipts
    omega

lemma receiptsBound (a : Clean G) (ρ : Pay α) :
    ∑ S ∈ centers G, receipts G ρ S ≤ (∑ p ∈ allP G, smallPay G ρ p) + ∑ p ∈ allP G, longPay G p := by
  have d : (centers G : Set (Fam α)).PairwiseDisjoint locks := by
    intro S x T y n
    exact disjoint_left.mpr fun _ m l => n (sameLock a (triBox x) (triBox y) m (lock l) (.inr rfl))
  have e : (usedFive G : Set (Fam α)).PairwiseDisjoint locks := by
    intro S x T y n
    obtain ⟨_,s,h⟩ := mem_filter.mp (mem_filter.mp x).1
    exact disjoint_left.mpr fun p m l => n (sameFive a.a s (mem_filter.mp (mem_filter.mp y).1).2.1 m (lock l) (h p m))
  unfold receipts selectedBonus
  rw [sum_add_distrib]
  apply Nat.add_le_add (collect d (fun _ x _ m => allMono (triBox x).sub (lock m)) _)
  rw [sum_comm]
  refine le_trans (sum_le_sum ?_) (collect e (fun _ x _ m =>
    allMono (mem_filter.mp (mem_filter.mp x).1).2.1.sub (lock m)) (longPay G))
  intro F x
  obtain ⟨_,s,h⟩ := mem_filter.mp (mem_filter.mp x).1
  have u : centers F ⊆ centers G := fun _ g => center (uncenter s g).1 ((uncenter s g).2.trans s.sub)
  have v : ∀ p ∈ locks F, longPay G p = 2 := fun p m =>
    ite_eq_left (show ∃ F ∈ usedFive G, p ∈ locks F from ⟨F,x,m⟩)
  have eq : (centers G).filter (· ∈ centers F) = centers F := by
    ext S
    exact mem_filter.trans ⟨And.right,fun y => ⟨u y,y⟩⟩
  unfold share
  rw [← sum_filter,eq,sum_const,sum_congr rfl v,sum_const,smul_eq_mul,smul_eq_mul]
  exact (Nat.mul_div_le _ _).trans (by rw [mul_comm])

theorem integer71 (a : Clean G) {ρ : Pay α} (f : Fair ρ) :
    92*G.card ≤ ∑ p ∈ allP G, initial G ρ p := by
  have union : (branches G).biUnion id = G := by
    apply Subset.antisymm (biUnion_subset.mpr (fun B h => (branchMem.mp h).sub))
    intro e h
    obtain ⟨B,b,m⟩ := componentExists a.a h
    exact mem_biUnion.mpr ⟨B,branchMem.mpr b,m⟩
  have edges : G.card = ∑ B ∈ branches G, B.card := by
    have l : (branches G : Set (Fam α)).PairwiseDisjoint id := fun _ h _ t n =>
      apart a.a (branchMem.mp h) (branchMem.mp t) n
    exact (congrArg card union.symm).trans (card_biUnion l)
  have sd : (branches G : Set (Fam α)).PairwiseDisjoint shadow := by
    intro B h D t n
    exact disjoint_left.mpr fun _ x y => n (unique (branchMem.mp h) (branchMem.mp t) x y)
  have inc := collect (disGrant a) (fun _ _ => filter_subset _ _) (receipts G ρ)
  have rt := collect (disRoot a) (Z:=(branches G).filter (fun R => R.card = 1))
    (fun _ _ _ x => mem_filter.mpr ⟨(mem_filter.mp x).1,(mem_filter.mp x).2.1⟩) (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at rt
  let Q := near G \ shadow G
  have sub : (branches G).biUnion (raw G) ⊆ Q := by
    apply biUnion_subset.mpr
    intro D h p m
    exact mem_sdiff.mpr ⟨nearMono (branchMem.mp h).sub (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩
  have l := card_le_card sub
  rw [card_biUnion (disRaw a)] at l
  have s := card_le_card (show (branches G).biUnion shadow ⊆ shadow G from
    biUnion_subset.mpr fun _ h => shadowMono (branchMem.mp h).sub)
  rw [card_biUnion sd] at s
  have z := sum_le_sum (s:=branches G) fun _ h => oneComponent a f (branchMem.mp h)
  simp only [sum_add_distrib,← mul_sum,← edges] at z
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at z
  have w := inc.trans (receiptsBound a ρ)
  have shc : ∀ p ∈ shadow G, light G p = 31 := fun _ h => ite_eq_left h
  have qc : ∀ p ∈ Q, light G p = 29 := by
    intro p h
    obtain ⟨m,n⟩ := mem_sdiff.mp h
    rw [light,ite_eq_right n,ite_eq_left m]
  have j := sum_le_sum_of_subset (f:=light G) (show shadow G ∪ Q ⊆ allP G from
    union_subset (filter_subset _ _) (sdiff_subset.trans (filter_subset _ _)))
  rw [sum_union (show Disjoint (shadow G) Q from disjoint_sdiff_self_right),
    sum_congr rfl shc,sum_congr rfl qc,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at j
  unfold initial
  rw [sum_add_distrib,sum_add_distrib]
  omega

end
end BES.Revision.RowOne
end
