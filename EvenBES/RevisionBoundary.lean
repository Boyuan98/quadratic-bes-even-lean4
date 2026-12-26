module
public import Paper
@[expose] public section
/-! Numerical endpoints and comparison between the two weight allocations.
    These lemmas are only about the displayed inequalities. -/
namespace BES.Revision.Boundary

/-- Costs in the original units, with the two-edge witness still allowed
    at a single contact. The paired-block caps include the neighbour. -/
theorem singleContact :
    2 * (28 + max 31 (4*10)) + 31 ≤ (2*97:ℕ) ∧
    150 + max 150 (4*50) + 75 ≤ (450:ℕ) ∧
    1 + max 1 (4/3 : ℚ) ≤ 5/2 := by norm_num

/-- The two exact equalities in Section 8. -/
theorem firstRows : 26+31+4*10 = (97:ℕ) ∧ 15+13*4+30 = (97:ℕ) := by decide

/-- The half-size option and the three exact margins against 36a. -/
theorem halfAndMargins :
    (3/2:ℚ)=(2+1)/2 ∧
    (4/5:ℚ)*(14*13/2-22)-1-36=91/5 ∧
    (4/5:ℚ)*(14*13/2+24-22)-1-2*36=7/5 ∧
    (4/5:ℚ)*(26*25/2-22)-1-4*36=487/5 := by norm_num

/-- The last equality in the source manuscript, and its replacement. -/
theorem lastRows (ε : ℝ) (h : 0 ≤ ε) :
    let ρ := (1-3*ε)/2
    15*ε + 4*(ρ-ε) + 1-ε = 3+4*ε ∧
    4*75+150 = (450:ℕ) ∧ (450:ℝ) ≤ 150*(3+4*ε) := by
  dsimp only
  exact ⟨by ring, rfl, by linarith⟩

/-- The point at which the five- and seven-edge rows can first continue. -/
theorem threshold {q f g : ℕ} (hq : 9 ≤ q) (hf : 31 ≤ f)
    (grow : 2*(q-2)*f ≤ g+49) :
    f+4 ≤ g ∧ (2*q+12 ≤ f → 2*(q+2)+12 ≤ g) := by
  have e := Nat.mul_le_mul_right f (show 14 ≤ 2*(q-2) by omega)
  omega

/-- The arithmetic of the initial two rows of the induction. -/
theorem thresholdStart {f g : ℕ} (hf : 12 ≤ f+4) (hg : 10*f ≤ g+49) :
    8 ≤ f ∧ 23 ≤ 1+2*(1+2+f) ∧ 31 ≤ g ∧ 2*9+12 ≤ g := by omega

/-- Total losses for missing diamonds are charged using the two
    descendant ratios. Neither count is required to be strictly positive. -/
theorem missing (D n x y : ℝ) (hD : 0 < D) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (bound : D-n ≤ (4/31)*D*x+(29/1904)*D*y) :
    let ε := 1/(2*D+1)
    300*ε*(4/31)*D < 30 ∧ 300*ε*(29/1904)*D < 3 ∧
    150*(1-ε*(1+2*n)) = 300*ε*(D-n) ∧
    300*ε*(D-n) ≤ 30*x+3*y := by
  have d : 0 < 2*D+1 := by linarith
  let ε := 1/(2*D+1)
  have e : 0 < ε := by unfold ε; positivity
  have u : ε*(2*D+1)=1 := one_div_mul_cancel d.ne'
  have v : 300*ε*(4/31)*D < 30 := by linarith
  have w : 300*ε*(29/1904)*D < 3 := by linarith
  refine ⟨v,w,?_,?_⟩
  · change 150*(1-ε*(1+2*n))=300*ε*(D-n)
    linarith
  · change 300*ε*(D-n) ≤ 30*x+3*y
    have a := mul_le_mul_of_nonneg_left bound (show 0 ≤ 300*ε by positivity)
    have b := mul_le_mul_of_nonneg_right v.le hx
    have c := mul_le_mul_of_nonneg_right w.le hy
    linarith

/-- If t copies use a common root, either the two new edges or
    the single additional contribution pays for all repeated allowances. -/
theorem sharedRoot (D t : ℝ) (d : 41715 ≤ D) (n : 2 ≤ t) (m : t ≤ 3) :
    let ε := 1/(2*D+1)
    0 ≤ 150*(t-1)*ε ∧ 150*(t-1)*ε ≤ 300*ε ∧ 300*ε < 30 := by
  have hd : 0 < 2*D+1 := by linarith
  dsimp only
  refine ⟨mul_nonneg (by linarith) (by positivity),?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [← mul_div_assoc,div_lt_iff₀ hd]
    linarith

end BES.Revision.Boundary
end
