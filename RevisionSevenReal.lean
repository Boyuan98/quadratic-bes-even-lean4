module
public import RevisionSevenSum
@[expose] public section
/-!
Lemma 7.1 for every real split at the two gaps of a simple group.
Only those groups need a choice. The total is independent of the split.
-/
namespace BES.Revision.RowOne
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open BES.Revision.Sparse
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α}
  {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}

def simple (G : Fam α) := (centers G).filter fun S => anchored G S ∧ ¬ Ext G S 5

def legal (G : Fam α) (w : Fam α → Finset α → ℝ) :=
  ∀ K ∈ simple G, (∀ p ∈ locks K, 0 ≤ w K p) ∧ ∑ p ∈ locks K, w K p = 28

def realWeight (G : Fam α) (w : Fam α → Finset α → ℝ) (p : Finset α) :=
  if mark G p ∈ simple G ∧ p ∈ locks (mark G p) then w (mark G p) p + (longPay G p:ℝ)
  else (initial G equalPay p:ℝ)

lemma weightedGap (a : Clean G) (h : K ∈ simple G) (x : p ∈ locks K)
    (w : Fam α → Finset α → ℝ) :
    realWeight G w p = w K p + (longPay G p:ℝ) ∧ initial G equalPay p = 14 + longPay G p := by
  obtain ⟨u,g,e⟩ := mem_filter.mp h
  have b := triBox u
  have y := freeShadow a b x (.inl rfl)
  have n : p ∉ near G := by
    intro m
    obtain ⟨_,_,_,_,s⟩ := nearExt a b x m
    exact e ⟨_,s,subset_union_left⟩
  constructor
  · simp [realWeight,markEq a b x,h,x]
  rw [initial,atPrimary a g b x]
  simp [price,(pairOfGaps a g).2,n,e,Seven.light,y,equalPay]

lemma extraBound : longPay G p ≤ 2 := by unfold longPay;split <;> omega

lemma independentSum (a : Clean G) {w : Fam α → Finset α → ℝ} (f : legal G w) :
    ∑ p ∈ allP G, realWeight G w p = ∑ p ∈ allP G, (initial G equalPay p:ℝ) := by
  let D := (simple G).biUnion locks
  have inc : D ⊆ allP G := biUnion_subset.mpr fun _ h _ x =>
    allMono (triBox (mem_filter.mp h).1).sub (lock x)
  have pw : (simple G : Set (Fam α)).PairwiseDisjoint locks := by
    intro S x T y n
    exact disjoint_left.mpr fun _ m l => n (sameLock a (triBox (mem_filter.mp x).1)
      (triBox (mem_filter.mp y).1) m (lock l) (.inr rfl))
  rw [← sum_sdiff inc,← sum_sdiff inc (f:=fun p => (initial G equalPay p : ℝ))]
  congr 1
  · apply sum_congr rfl
    intro p m
    apply ite_eq_right
    exact fun h => (mem_sdiff.mp m).2 (mem_biUnion.mpr ⟨_,h.1,h.2⟩)
  dsimp [D]
  rw [sum_biUnion pw,sum_biUnion pw]
  apply sum_congr rfl
  intro K h
  rw [sum_congr rfl (fun p m => (weightedGap a h m w).1),
    sum_congr rfl (fun p m => congrArg (Nat.cast : ℕ → ℝ) (weightedGap a h m w).2)]
  simp only [Nat.cast_add,Nat.cast_ofNat,sum_add_distrib,(f K h).2,sum_const,
    (pairOfGaps a (mem_filter.mp h).2.1).2]
  norm_num

theorem lemma71 (a : Clean G) {w : Fam α → Finset α → ℝ} (f : legal G w) :
    (∀ p, 0 ≤ realWeight G w p ∧ realWeight G w p ≤ 31) ∧
    (∀ p, realWeight G w p ≠ 0 → Witness G p 1 ∨ Witness G p 2 ∨ Witness G p 3 ∨ Witness G p 5) ∧
    92*(G.card:ℝ) ≤ ∑ p ∈ allP G, realWeight G w p := by
  refine ⟨?_,?_,?_⟩
  · intro p
    unfold realWeight
    split
    next h =>
      obtain ⟨y,z⟩ := f _ h.1
      have l := single_le_sum (f:=w (mark G p)) y h.2
      have k : (longPay G p:ℝ) ≤ 2 := by exact_mod_cast extraBound (G:=G) (p:=p)
      exact ⟨add_nonneg (y _ h.2) (Nat.cast_nonneg _),by linarith⟩
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast (dominated a equalPay p).trans (ceiling a equalFair)⟩
  · intro p n
    unfold realWeight at n
    split at n
    next h => exact .inr (.inr (.inl ((triBox (mem_filter.mp h.1).1).wit (lock h.2))))
    have v : initial G equalPay p ≠ 0 := by exact_mod_cast n
    have z : score G equalPay p ≠ 0 := fun z => v (Nat.eq_zero_of_le_zero ((dominated a equalPay p).trans z.le))
    exact (support z).elim Or.inl (fun g => g.elim (fun m => .inr (.inl m))
      (fun j => j.elim (fun m => .inr (.inr (.inl m)))
        (fun k => k.elim (fun m => .inr (.inr (.inr m))) (fun m => .inl ((shOne a.a).mp m)))))
  rw [independentSum a f]
  exact_mod_cast integer71 a equalFair

end
end BES.Revision.RowOne
end
