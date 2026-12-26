module
public import Seeds
@[expose] public section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

variable {α γ : Type} [DecidableEq α] {U J : Finset α} {p : ℝ}

def coin (U : Finset α) (p : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ S ∈ U.powerset, (p^S.card * (1-p)^(U \ S).card) * f S

lemma coinMono (hp : 0 ≤ p) (lp : p ≤ 1) {f g : Finset α → ℝ}
    (h : ∀ S ⊆ U, f S ≤ g S) : coin U p f ≤ coin U p g := by
  have := sub_nonneg.mpr lp
  exact sum_le_sum (fun S m => mul_le_mul_of_nonneg_left (h S (mem_powerset.mp m)) (by positivity))

lemma coinAdd (U : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    coin U p (fun S => f S + g S) = coin U p f + coin U p g := by
  simp [coin,mul_add,sum_add_distrib]

lemma coinMul (U : Finset α) (p c : ℝ) (f : Finset α → ℝ) :
    coin U p (fun S => c * f S) = c * coin U p f := by
  unfold coin
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

lemma coinSum (U : Finset α) (p : ℝ) (K : Finset γ) (f : γ → Finset α → ℝ) :
    coin U p (fun S => ∑ j ∈ K, f j S) = ∑ j ∈ K, coin U p (f j) := by
  simp only [coin,mul_sum]
  exact sum_comm

lemma coinConst (U : Finset α) (p c : ℝ) : coin U p (fun _ => c) = c := by
  have z := prod_add (fun _ : α => p) (fun _ => 1-p) U
  simp only [prod_const,show p+(1-p)=1 by ring,one_pow] at z
  unfold coin
  rw [← sum_mul,← z,one_mul]

lemma coinAll (p : ℝ) (h : J ⊆ U) :
    coin U p (fun S => if J ⊆ S then 1 else 0) = p^J.card := by
  let g := fun x : α => if x ∈ J then (0:ℝ) else 1-p
  have lhs : (∏ x ∈ U, (p+g x)) = p^J.card := by
    rw [← prod_sdiff h]
    have y : ∀ x ∈ U \ J, p + g x = 1 := by
      intro x m
      simp [g,(mem_sdiff.mp m).2]
    have z : ∀ x ∈ J, p + g x = p := by
      intro x m
      simp [g,m]
    rw [prod_congr rfl y,prod_congr rfl z,prod_const,prod_const,one_pow,one_mul]
  rw [← lhs,prod_add (fun _ : α => p) g]
  unfold coin
  apply sum_congr rfl
  intro S _
  dsimp only
  by_cases j : J ⊆ S
  · have y : ∀ x ∈ U \ S, g x = 1-p := by
      intro x m
      exact ite_eq_right (fun l => (mem_sdiff.mp m).2 (j l))
    rw [ite_eq_left j,mul_one,prod_congr rfl y,prod_const,prod_const]
  obtain ⟨x,m,n⟩ := not_subset.mp j
  rw [ite_eq_right j,mul_zero,prod_eq_zero (f:=g) (mem_sdiff.mpr ⟨h m,n⟩) (by simp [g,m]),mul_zero]

lemma coinCard (U : Finset α) (p : ℝ) :
    coin U p (fun S => (S.card:ℝ)) = U.card*p := by
  unfold coin
  have e : ∀ S ∈ U.powerset, (S.card:ℝ) = ∑ i ∈ U, if ({i} : Finset α) ⊆ S then (1:ℝ) else 0 := by
    intro S m
    have y : U.filter (· ∈ S) = S := by
      ext x
      exact mem_filter.trans ⟨And.right,fun h => ⟨mem_powerset.mp m h,h⟩⟩
    simp only [singleton_subset_iff,← sum_filter,y,sum_const,nsmul_eq_mul,mul_one]
  rw [sum_congr rfl (fun S m => congrArg (_ * ·) (e S m))]
  change coin U p (fun S => ∑ i ∈ U, if ({i} : Finset α) ⊆ S then (1:ℝ) else 0) = _
  rw [coinSum U p U (fun i S => if ({i} : Finset α) ⊆ S then 1 else 0)]
  have y : ∀ i ∈ U, coin U p (fun S => if ({i} : Finset α) ⊆ S then 1 else 0) = p :=
    fun i h => by rw [coinAll p (singleton_subset_iff.mpr h),card_singleton,pow_one]
  rw [sum_congr rfl y,sum_const,nsmul_eq_mul]

end
end BES.Construct
end
