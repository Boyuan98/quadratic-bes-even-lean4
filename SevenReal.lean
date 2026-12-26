module
public import SevenSum
@[expose] public section
namespace BES.Seven
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k : ℕ}

def flexible (G : Fam α) := (centers G).filter fun K => ¬ Ext G K 5 ∧ (locks K).card = 2
def FairReal (G : Fam α) (w : Fam α → Finset α → ℝ) :=
  ∀ K ∈ flexible G, (∀ p ∈ locks K, 0 ≤ w K p) ∧ ∑ p ∈ locks K, w K p = 28
def equalPay : Pay α := fun _ _ => 14
lemma equalFair : Fair (equalPay (α:=α)) := by
  intro S c
  unfold equalPay
  rw [sum_const,c];decide
def realScore (G : Fam α) (w : Fam α → Finset α → ℝ) (p : Finset α) :=
  if mark G p ∈ flexible G ∧ p ∈ locks (mark G p) then w (mark G p) p + (far G p:ℝ)
  else (score G equalPay p:ℝ)
lemma flexEq (a : Clean G) (h : K ∈ flexible G) (x : p ∈ locks K)
    (w : Fam α → Finset α → ℝ) :
    realScore G w p = w K p + (far G p:ℝ) ∧ score G equalPay p = 14 + far G p := by
  obtain ⟨u,e,c⟩ := mem_filter.mp h
  have b := triBox u
  have y := freeShadow a b x (.inl rfl)
  have n : p ∉ near G := by
    intro m
    obtain ⟨_,_,_,_,s⟩ := nearExt a b x m
    exact e ⟨_,s,subset_union_left⟩
  constructor
  · simp [realScore,markEq a b x,h,x]
  rw [score,midEq a b x]
  simp [price,c,n,e,light,y,equalPay]

lemma massEq (a : Clean G) {w : Fam α → Finset α → ℝ} (f : FairReal G w) :
    ∑ p ∈ allP G, realScore G w p = ∑ p ∈ allP G, (score G equalPay p:ℝ) := by
  let D := (flexible G).biUnion locks
  have inc : D ⊆ allP G := biUnion_subset.mpr fun _ h _ x =>
    allMono (triBox (mem_filter.mp h).1).sub (lock x)
  have pw : (flexible G : Set (Fam α)).PairwiseDisjoint locks := by
    intro S x T y n
    exact disjoint_left.mpr fun _ m l => n (sameLock a (triBox (mem_filter.mp x).1)
      (triBox (mem_filter.mp y).1) m (lock l) (.inr rfl))
  rw [← sum_sdiff inc,← sum_sdiff inc (f:=fun p => (score G equalPay p : ℝ))]
  congr 1
  · apply sum_congr rfl
    intro p m
    apply ite_eq_right
    exact fun h => (mem_sdiff.mp m).2 (mem_biUnion.mpr ⟨_,h.1,h.2⟩)
  dsimp [D]
  rw [sum_biUnion pw,sum_biUnion pw]
  apply sum_congr rfl
  intro K h
  rw [sum_congr rfl (fun p m => (flexEq a h m w).1),
    sum_congr rfl (fun p m => congrArg (Nat.cast : ℕ → ℝ) (flexEq a h m w).2)]
  simp only [Nat.cast_add,Nat.cast_ofNat,sum_add_distrib,(f K h).2,sum_const,
    (mem_filter.mp h).2.2]
  norm_num

theorem real71 (a : Clean G) {w : Fam α → Finset α → ℝ} (f : FairReal G w) :
    (∀ p, 0 ≤ realScore G w p ∧ realScore G w p ≤ 31) ∧
    (∀ p, realScore G w p ≠ 0 → Witness G p 1 ∨ Witness G p 2 ∨ Witness G p 3 ∨ Witness G p 5) ∧
    92*(G.card:ℝ) ≤ ∑ p ∈ allP G, realScore G w p := by
  refine ⟨?_,?_,?_⟩
  · intro p
    unfold realScore
    split
    next h =>
      obtain ⟨y,z⟩ := f _ h.1
      have l := single_le_sum (f:=w (mark G p)) y h.2
      have k : (far G p:ℝ) ≤ 2 := by exact_mod_cast farBound (G:=G) (p:=p)
      exact ⟨add_nonneg (y _ h.2) (Nat.cast_nonneg _),by linarith⟩
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast ceiling a equalFair (p:=p)⟩
  · intro p n
    unfold realScore at n
    split at n
    next h => exact .inr (.inr (.inl ((triBox (mem_filter.mp h.1).1).wit (lock h.2))))
    have v : score G equalPay p ≠ 0 := by exact_mod_cast n
    exact (support v).elim Or.inl (fun g => g.elim (fun m => .inr (.inl m))
      (fun j => j.elim (fun m => .inr (.inr (.inl m)))
        (fun k => k.elim (fun m => .inr (.inr (.inr m))) (fun m => .inl ((shOne a.a).mp m)))))
  rw [massEq a f]
  exact_mod_cast lemma71 a equalFair

end
end BES.Seven
end
