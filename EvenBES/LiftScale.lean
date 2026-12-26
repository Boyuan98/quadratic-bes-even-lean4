module
public import BadRates
@[expose] public section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}
variable {E L : ℕ → System} {I U J : Finset ℕ} {p a x c δ : ℝ}

structure Scale (r k b N : ℕ) (δ c x a p : ℝ) : Prop where
  lN : 1 ≤ N
  room : r*k+2 ≤ N
  lp : p ≤ 1
  hp : 0 ≤ p
  hx : 0 < x
  lx : x ≤ 1
  hc : 0 < c
  ha : 0 ≤ a
  coeff : δ*c = ((r+2:ℕ):ℝ)^2+3
  e : a*x^b = c*x
  pin : p*(N:ℝ)^r = a
  first : δ*poolCost (r+2) r k 1 a ≤ x*N
  second : δ*poolCost (r+2) r k 2 c*x ≤ 1

theorem chooseScale (u : 1 ≤ r) (h : 0 < δ) (k b : ℕ) :
    ∃ (N : ℕ) (c x a p : ℝ), Scale r k b N δ c x a p := by
  let c := (((r+2:ℕ):ℝ)^2+3)/δ
  have hc : 0 < c := by unfold c; positivity
  let z := δ*poolCost (r+2) r k 2 c
  have hz : 0 ≤ z := mul_nonneg h.le (poolNonneg _ _ _ _ hc.le)
  let x := 1/(z+1)
  have hx : 0 < x := by unfold x; positivity
  have lx : x ≤ 1 := (div_le_iff₀ (by linarith : 0 < z+1)).mpr (by linarith)
  let a := c*x/x^b
  have ha : 0 < a := by unfold a; positivity
  let y := δ*poolCost (r+2) r k 1 a
  obtain ⟨N,l⟩ := exists_nat_gt (max (max (y/x) a) ((r*k+2:ℕ):ℝ))
  obtain ⟨w,v⟩ := max_lt_iff.mp l
  obtain ⟨d,f⟩ := max_lt_iff.mp w
  have n : r*k+2 < N := by exact_mod_cast v
  have np : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have m : a ≤ (N:ℝ)^r := f.le.trans (by simpa using pow_le_pow_right₀ np u)
  refine ⟨N,c,x,a,a/(N:ℝ)^r,by omega,by omega,?_,by positivity,hx,lx,hc,ha.le,?_,?_,?_,?_,?_⟩
  · exact (div_le_iff₀ (by positivity : 0 < (N:ℝ)^r)).mpr (by simpa using m)
  · unfold c; field_simp
  · exact div_mul_cancel₀ _ (by positivity)
  · exact div_mul_cancel₀ _ (by positivity)
  · rw [mul_comm x]
    exact ((div_lt_iff₀ hx).mp d).le
  change z*(1/(z+1)) ≤ 1
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < z+1)]
  linarith

lemma Scale.gain (g : Scale r k b N δ c x a p) (h : 0 < δ)
    {M H : ℕ} {cost : ℝ} (size : M = N^(r+2)) (area : H ≤ ((r+2)*N)^2)
    (err : cost ≤ poolCost (r+2) r k 1 a*N + poolCost (r+2) r k 2 c*x^2*(N:ℝ)^2) :
    (H:ℝ)*x + δ*cost < δ*(M*(p*x^b)) := by
  have np : 0 < (N:ℝ) := by exact_mod_cast g.lN
  have hx := g.hx
  have ar : (H:ℝ) ≤ ((r+2:ℕ):ℝ)^2*(N:ℝ)^2 := by
    rw [mul_pow] at area
    exact_mod_cast area
  have e1 := mul_le_mul_of_nonneg_right ar hx.le
  have e2 := mul_le_mul_of_nonneg_left err h.le
  have e3 := mul_le_mul_of_nonneg_right g.first np.le
  have e4 := mul_le_mul_of_nonneg_right g.second (show 0 ≤ x*(N:ℝ)^2 by positivity)
  have eg : δ*(M*(p*x^b)) = (((r+2:ℕ):ℝ)^2+3)*x*(N:ℝ)^2 := by
    rw [size,Nat.cast_pow,pow_add,← g.coeff,mul_assoc δ c x,← g.e,← g.pin]
    ring
  rw [eg]
  linarith [show 0 < x*(N:ℝ)^2 by positivity]

end
end BES.Construct
end
