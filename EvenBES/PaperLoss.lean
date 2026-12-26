module
public import TreeLoss
@[expose] public section
namespace BES.Tree
open Finset
open scoped Classical
noncomputable section
variable {I J K B S T H : Shape} {p q r : Node} {i j l n m : ℕ}

def exactRate (j : ℕ) : ℝ :=
  max (1/(Rec.f j 1 : ℝ)) ((M j : ℝ)/Rec.f (j+1) 1)

lemma firstRate (g : Good B) (h : 3 ≤ B.card) (r : ℕ) (l : B.card ≤ r) :
    ((descendants B r).card:ℝ) / Rec.cumulative r ≤ exactRate B.card := by
  have pos (i : ℕ) (hi : 1 ≤ i) : 0 < Rec.f i 1 :=
    (Nat.factorial_pos _).trans_le (Rec.lower i hi)
  have p : 0 < (Rec.cumulative r:ℝ) := by
    exact_mod_cast (Nat.factorial_pos r).trans_le (Rec.bounds r (by omega)).1
  have bound (a b : ℕ) (pb : 0 < b)
      (x : b ≤ a * Rec.f B.card 1) (y : b*M B.card ≤ a * Rec.f (B.card+1) 1) :
      ((descendants B r).card:ℝ) / Rec.cumulative r ≤ (a:ℝ)/b := by
    rw [div_le_div_iff₀ p (by exact_mod_cast pb : 0 < (b:ℝ)),mul_comm]
    exact_mod_cast lossScaled g h x y r
  unfold exactRate
  by_cases u : M B.card * Rec.f B.card 1 ≤ Rec.f (B.card+1) 1
  · refine le_max_of_le_left ?_
    simpa only [Nat.cast_one] using bound 1 _ (pos B.card (by omega)) (by simp)
      (by rwa [one_mul,mul_comm])
  refine le_max_of_le_right ?_
  exact bound _ _ (pos _ (by omega)) (le_of_not_ge u) (by rw [mul_comm])

set_option maxHeartbeats 3000000 in
lemma laterRate (hj : 4 ≤ j) :
    1904 ≤ 29 * Rec.f j 1 ∧ 1904*M j ≤ 29 * Rec.f (j+1) 1 := by
  induction j,hj using Nat.le_induction with
  | base => decide +kernel
  | succ j h ih => exact advanceScaled _ _ _ (by omega) ih.1 ih.2

lemma exactRate_le (hj : 3 ≤ j) :
    exactRate j ≤ if j = 3 then 4/31 else 29/1904 := by
  have p (i : ℕ) (hi : 1 ≤ i) : 0 < (Rec.f i 1:ℝ) := by
    exact_mod_cast (Nat.factorial_pos i).trans_le (Rec.lower i hi)
  have bound (a b : ℕ) (pb : 0 < b) (x : b ≤ a * Rec.f j 1)
      (y : b * M j ≤ a * Rec.f (j+1) 1) : exactRate j ≤ (a:ℝ)/b := by
    have t : 0 < (b:ℝ) := by exact_mod_cast pb
    refine max_le ?_ ?_
    · rw [div_le_div_iff₀ (p _ (by omega)) t,one_mul]
      exact_mod_cast x
    rw [div_le_div_iff₀ (p _ (by omega)) t,mul_comm]
    exact_mod_cast y
  split
  · subst j
    simpa using bound 4 31 (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨x,y⟩ := laterRate (show 4 ≤ j by omega)
  simpa using bound 29 1904 (by decide) x y

/-- Lemma 4.2, including the ratio comparison before the numerical estimate. -/
theorem lemma42 (u : B ∈ forest n) (h : 3 ≤ B.card) :
    ((descendants B n).card:ℝ) / Rec.cumulative n ≤
      max (1/(Rec.f B.card 1 : ℝ)) ((M B.card : ℝ)/Rec.f (B.card+1) 1) ∧
    max (1/(Rec.f B.card 1 : ℝ)) ((M B.card : ℝ)/Rec.f (B.card+1) 1) ≤
      if B.card = 3 then 4/31 else 29/1904 :=
  ⟨firstRate (fstMem.mp u).1.1 h n (fstMem.mp u).2, exactRate_le h⟩

#print axioms lemma42

end
end BES.Tree
end
