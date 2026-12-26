module
public import Recurrence
public import Mathlib.Analysis.SpecialFunctions.Stirling
@[expose] public section
namespace BES.Rec
open Filter Topology Real

lemma answer12 (n : ℕ) :
    answer (12*n) = (2*(cumulative (3*n):ℝ)+1)/(12*(cumulative (3*n):ℝ)+4) := by
  have h : 3 ∣ 12*n := by omega
  simp [answer,h,D,cumulative,show 12*n/4 = 3*n by omega]

lemma error12 (n : ℕ) : answer (12*n) - 1/6 = 1/(36*(cumulative (3*n):ℝ)+12) := by
  rw [answer12,gain]

lemma inc (r : ℕ) : cumulative r < cumulative (r+1) := by
  have g := lower (r+1) (by omega)
  have p := Nat.factorial_pos (r+1)
  rw [step]; omega

theorem decreasing : StrictAnti (fun n : ℕ => answer (12*n)) := by
  intro i j h
  have u := strictMono_nat_of_lt_succ inc (show 3*i < 3*j by omega)
  have v : (cumulative (3*i):ℝ) < cumulative (3*j) := by exact_mod_cast u
  have l : 1 / (36*(cumulative (3*j):ℝ)+12) < 1 / (36*(cumulative (3*i):ℝ)+12) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  change answer (12*j) < answer (12*i)
  linarith [error12 i,error12 j]

theorem candidateLimit : Tendsto (fun n : ℕ => answer (12*n)) atTop (𝓝 (1/6)) := by
  have h : Tendsto (fun n : ℕ => 36*(cumulative (3*n):ℝ)+12) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have le := (Nat.self_le_factorial (3*n)).trans (bounds (3*n) (by omega)).1
    have l : (n:ℝ) ≤ cumulative (3*n) := by exact_mod_cast (show n ≤ cumulative (3*n) by omega)
    have nn := Nat.cast_nonneg (α := ℝ) n
    linarith
  have z : Tendsto (fun n : ℕ => answer (12*n) - 1/6) atTop (𝓝 0) := by
    simp_rw [error12,one_div]
    exact h.inv_tendsto_atTop
  simpa using z.add_const ((1:ℝ)/6)

-- A uniform version of the logarithmic error bound in Corollary 1.2.
lemma logs (r : ℕ) (hr : 1 ≤ r) :
    |log (36*(cumulative r:ℝ)+12) - (r:ℝ)*log (4*(r:ℝ))| ≤ 57*(r:ℝ) := by
  obtain ⟨lo,hi⟩ := bounds r hr
  have one : (1:ℝ) ≤ r := by exact_mod_cast hr
  have pos : (0:ℝ) < r := by linarith
  have main : (r.factorial:ℝ) ≤ cumulative r := by exact_mod_cast lo
  have fpos : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have ra := log_nonneg one
  have b := Stirling.le_log_factorial_stirling (n:=r) (by omega)
  have g := log_le_log fpos (show (r.factorial : ℝ) ≤ 36*(cumulative r:ℝ)+12 by linarith)
  have pi := log_nonneg (show (1:ℝ) ≤ 2*Real.pi by linarith [Real.two_le_pi])
  have u : cumulative r ≤ r*(8^r*r^r) :=
    hi.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (by omega)) r.factorial_le_pow))
  have ur : (cumulative r:ℝ) ≤ (r:ℝ)*(8^r*(r:ℝ)^r) := by exact_mod_cast u
  have v : (1:ℝ) ≤ cumulative r := by
    exact_mod_cast (show 1 ≤ cumulative r from (Nat.factorial_pos r).trans_le lo)
  have up := log_le_log (by positivity : 0 < 36*(cumulative r:ℝ)+12)
    (show 36*(cumulative r:ℝ)+12 ≤ 48*((r:ℝ)*(8^r*(r:ℝ)^r)) by linarith)
  rw [log_mul (by norm_num) (by positivity),log_mul pos.ne' (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow] at up
  rw [log_mul (by norm_num : (4:ℝ) ≠ 0) pos.ne',abs_le]
  have l4 := log_le_self (by norm_num : (0:ℝ) ≤ 4)
  have l8 := log_le_self (by norm_num : (0:ℝ) ≤ 8)
  have l48 := log_le_self (by norm_num : (0:ℝ) ≤ 48)
  have log4 := log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have lr := log_le_self pos.le
  constructor <;> nlinarith

theorem candidateRate (n : ℕ) (hn : 1 ≤ n) :
    |log (answer (12*n) - 1/6) + ((12*n:ℕ):ℝ)/4*log ((12*n:ℕ):ℝ)| ≤
      15*((12*n:ℕ):ℝ) := by
  have b := logs (3*n) (by omega)
  rw [error12,one_div,log_inv]
  push_cast at *
  rw [show (12:ℝ)*n = 4*(3*(n:ℝ)) by ring]
  rw [abs_le] at *
  have := Nat.cast_nonneg (α:=ℝ) n
  constructor <;> linarith
#print axioms decreasing
#print axioms candidateLimit
#print axioms candidateRate
end BES.Rec
end

@[expose] public section
namespace BES.Rec
open Filter Topology
def EvenLimit (x : ℝ) := ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
  (∀ n, Even (f n)) ∧ Tendsto (fun n => answer (f n)) atTop (𝓝 x)

theorem evenLimits (x : ℝ) :
    EvenLimit x ↔ x = 1/6 ∨ x = 2/11 ∨ x = 3/16 := by
  constructor
  · rintro ⟨f,lim,ev,conv⟩
    have div : Tendsto (fun n => f n / 12) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [tendsto_atTop.1 lim (12*b)] with n hn
      omega
    have h := candidateLimit.comp div
    have z := ((conv.sub_const ((3:ℝ)/16)).mul (conv.sub_const ((2:ℝ)/11))).mul (conv.sub h)
    have eq : (fun n => (answer (f n) - 3/16)*(answer (f n) - 2/11)*
          (answer (f n) - answer (12*(f n/12)))) = (fun _ => (0:ℝ)) := by
      funext n
      obtain ⟨k,hk⟩ := ev n
      by_cases m : 3 ∣ f n
      · by_cases t : f n % 12 = 6
        · have v : answer (f n) = 2/11 := by simp [answer,m,t]
          rw [v];ring
        · rw [show 12*(f n/12) = f n by omega];ring
      · have v : answer (f n) = 3/16 := by simp [answer,m]
        rw [v];ring
    have l : (x-3/16)*(x-2/11)*(x-1/6) = 0 := by
      apply tendsto_nhds_unique z
      change Tendsto (fun n => (answer (f n) - 3/16)*(answer (f n) - 2/11)*
        (answer (f n) - answer (12*(f n/12)))) atTop (𝓝 (0:ℝ))
      rw [eq]; exact tendsto_const_nhds
    simp only [mul_eq_zero,sub_eq_zero] at l
    tauto
  · rintro (rfl|rfl|rfl)
    · refine ⟨fun n => 12*n,tendsto_atTop_mono (fun n => by dsimp;omega) tendsto_id,
        fun n => ⟨6*n,by dsimp;omega⟩,candidateLimit⟩
    · refine ⟨fun n => 12*n+6,tendsto_atTop_mono (fun n => by dsimp;omega) tendsto_id,
        fun n => ⟨6*n+3,by dsimp;omega⟩,?_⟩
      have e : ∀ n, answer (12*n+6) = 2/11 := by
        intro n; unfold answer; split_ifs <;> first | rfl | omega
      simp_rw [e];exact tendsto_const_nhds
    · refine ⟨fun n => 12*n+8,tendsto_atTop_mono (fun n => by dsimp;omega) tendsto_id,
        fun n => ⟨6*n+4,by dsimp;omega⟩,?_⟩
      have e : ∀ n, answer (12*n+8) = 3/16 := by
        intro n; unfold answer; split_ifs <;> first | rfl | omega
      simp_rw [e];exact tendsto_const_nhds
#print axioms evenLimits
end BES.Rec
end
