module
public import Statement
@[expose] public section
namespace BES.Templates
open Finset
open scoped Classical
noncomputable section
variable {e p d : ℕ}
lemma proportional (n : 0 < e) (eq : p*(2*d+1) = e*(6*d+2)) :
    ∃ t : ℕ, 1 ≤ t ∧ e = t*(2*d+1) ∧ p = t*(6*d+2) := by
  have x : (3*e-p)*(2*d+1) = e := by
    rw [Nat.sub_mul,eq,show 3*e*(2*d+1) = e*(6*d+2)+e by ring]
    omega
  have y : p*(2*d+1) = (3*e-p)*(6*d+2)*(2*d+1) := by
    rw [eq,mul_right_comm (3*e-p),x]
  refine ⟨3*e-p,?_,x.symm,?_⟩
  · by_contra! h
    rw [show 3*e-p=0 by omega,zero_mul] at x
    omega
  exact Nat.eq_of_mul_eq_mul_right (by omega) y

lemma exactRatio (pos : 0 < p) :
    (e:ℝ)/(2*(p:ℝ)) = (2*(d:ℝ)+1)/(12*(d:ℝ)+4) ↔ p*(2*d+1) = e*(6*d+2) := by
  have py : (0:ℝ) < p := by exact_mod_cast pos
  have nn : (0:ℝ) ≤ d := Nat.cast_nonneg _
  rw [div_eq_div_iff (by linarith) (by linarith)]
  have v : p*(2*d+1) = e*(6*d+2) ↔
      (p:ℝ)*(2*(d:ℝ)+1) = (e:ℝ)*(6*(d:ℝ)+2) := by norm_cast
  rw [v]
  constructor <;> intro h <;> linarith


lemma ratioIff {a b : ℕ} (pos : 0 < p) (pb : 0 < b) :
    (e:ℝ)/(2*(p:ℝ)) = (a:ℝ)/(2*(b:ℝ)) ↔ p*a = e*b := by
  have py : (0:ℝ) < p := by exact_mod_cast pos
  have by' : (0:ℝ) < b := by exact_mod_cast pb
  rw [div_eq_div_iff (by linarith) (by linarith)]
  rw [show p*a = e*b ↔ (p:ℝ)*a = e*(b:ℝ) by norm_cast]
  constructor <;> intro h <;> linarith

lemma coprimeScale {a b : ℕ} (pa : 0 < a) (n : 0 < e) (cop : Nat.Coprime a b)
    (eq : p*a = e*b) : ∃ t : ℕ, 1 ≤ t ∧ e=t*a ∧ p=t*b := by
  have v : a ∣ e*b := by rw [← eq];exact dvd_mul_left _ _
  obtain ⟨t,rfl⟩ := cop.dvd_of_dvd_mul_right v
  refine ⟨t,?_,mul_comm _ _,Nat.eq_of_mul_eq_mul_right pa ?_⟩
  · by_contra! h
    rw [show t=0 by omega,mul_zero] at n
    omega
  rw [eq];ring

/-- Rounding a strict rational upper bound gives a uniform loss in
    terms of either the number of pairs or the number of edges. -/
theorem rounding {a b : ℕ} {x : ℝ} (pp : 0 < p) (bb : 0 < b)
    (bound : b*e < a*p) (val : x = (a:ℝ)/(2*b)) :
    1/(2*(b:ℝ)*p) ≤ x - (e:ℝ)/(2*p) ∧
    x/((b:ℝ)*e+1) ≤ x - (e:ℝ)/(2*p) := by
  have h : (b:ℝ)*e+1 ≤ (a:ℝ)*p := by exact_mod_cast bound
  have hp : (0:ℝ) < p := by exact_mod_cast pp
  have hb : (0:ℝ) < b := by exact_mod_cast bb
  rw [val]
  constructor
  · field_simp
    linarith only [h]
  have t := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ (b:ℝ)*e)
  field_simp
  linarith only [t]

end
end BES.Templates
end
