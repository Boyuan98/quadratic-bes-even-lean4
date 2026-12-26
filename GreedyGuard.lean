module
public import GreedyUniform
public import Mathlib.Analysis.Complex.Exponential
@[expose] public section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}
variable {G : Aim} {ε : ℝ}

open Real

def target (j : ℕ) : ℝ := 1/(2*j)

lemma targetPos (p : 1 ≤ j) : 0 < target j := by
  have : 0 < (j:ℝ) := by exact_mod_cast p
  unfold target; positivity

lemma targetLe (p : 1 ≤ j) : target j ≤ 1 := by
  have : 1 ≤ (j:ℝ) := by exact_mod_cast p
  unfold target
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma stay (a : ℝ) (p : 0 ≤ a) (l : 2*a ≤ 1) : exp (-(2*a)) ≤ 1-a := by
  have z := Real.add_one_le_exp (2*a)
  have e : 1 ≤ (1-a)*(2*a+1) := by nlinarith
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  exact e.trans (mul_le_mul_of_nonneg_left z (by linarith))

structure Guard (n r k j g : ℕ) (G : Aim) : Prop where
  unit : G.Unit
  linear : G.w = 1-rho n r g*G.z
  lower : exp (-(2*speed r k j*G.z)) ≤ G.v

lemma guardZero (r k j n g : ℕ) (h : ℕ → ℕ) : Guard n r k j g (orbit n r k j g h 0) := by
  refine ⟨?_,?_,?_⟩
  · constructor <;> norm_num [orbit]
  · simp [orbit]
  simp [orbit]

def increment (r k j : ℕ) (z : ℝ) := (1-2*j*z)^j * exp (-(2*speed r k j))

variable {Z : ℝ}

lemma margin (p : 1 ≤ j) (l : Z < target j) : 0 < 1-2*j*Z := by
  have : 0 < (j:ℝ) := by exact_mod_cast p
  rw [target,lt_div_iff₀ (by positivity)] at l
  linarith

lemma incrementPos (r k : ℕ) (p : 1 ≤ j) (l : Z < target j) : 0 < increment r k j Z := by
  have := margin p l
  unfold increment
  positivity

lemma Board.Regular.fluxLower (w : H.Regular n g h) (l : Z < target j)
    (a : Guard n r k j g G) (u : G.z ≤ Z) : increment r k j Z ≤ flux G j := by
  have y : 1-2*j*Z ≤ G.w := by
    rw [a.linear]
    exact sub_le_sub_left (mul_le_mul w.rhoLe u a.unit.zp (by positivity)) _
  have sp := speedLe r k j
  have z : exp (-(2*speed r k j)) ≤ G.v :=
    le_trans (exp_le_exp.mpr (by nlinarith [a.unit.zl])) a.lower
  exact mul_le_mul (pow_le_pow_left₀ (margin H.jp l).le y _) z (exp_pos _).le (pow_nonneg a.unit.wp _)

lemma Board.Regular.protect (w : H.Regular n g h) (a : Guard n r k j g G)
    (safe : G.z + dt n ≤ target j)
    (tiny : 2*speed r k j*dt n ≤ 1) :
    Guard n r k j g (jump n r k j g h G) := by
  let d := dt n*flux G j
  let b := speed r k j
  have dp : 0 ≤ d := mul_nonneg (dtPos w.pos).le (fluxNN a.unit j)
  have dl : d ≤ dt n := mul_le_of_le_one_right (dtPos w.pos).le (fluxLe a.unit j)
  have bp : 0 ≤ b := by unfold b; linarith [speedLe r k j]
  have bd : 2*(d*b) ≤ 1 := by
    unfold b at *
    nlinarith
  have hl : d*haz n r k h G ≤ d*b := mul_le_mul_of_nonneg_left (w.hazLe a.unit) dp
  have z := a.unit.zp
  have z' : 0 ≤ G.z + d := add_nonneg z dp
  have l : G.z + d ≤ target j := (add_le_add le_rfl dl).trans safe
  have lin : G.w - d*rho n r g = 1-rho n r g*(G.z+d) := by rw [a.linear];ring
  have il : 0 ≤ G.w - d*rho n r g := by
    rw [lin,sub_nonneg]
    have : 0 < (j:ℝ) := by exact_mod_cast H.jp
    rw [target,le_div_iff₀ (by positivity)] at l
    exact (mul_le_mul_of_nonneg_right w.rhoLe z').trans (by linarith)
  have e : exp (-(2*b*(G.z+d))) ≤ G.v - d*haz n r k h G*G.v := by
    rw [show -(2*b*(G.z+d)) = -(2*b*G.z) + -(2*(d*b)) by ring,exp_add]
    have t := (stay _ (mul_nonneg dp bp) bd).trans (sub_le_sub_left hl 1)
    exact (mul_le_mul a.lower t (exp_pos _).le a.unit.vp).trans (le_of_eq (by ring))
  refine ⟨⟨z',il,(exp_pos _).le.trans e,l.trans (targetLe H.jp),?_,?_⟩,lin,e⟩
  · exact (sub_le_self _ (mul_nonneg dp (rhoNN _ _ _))).trans a.unit.wl
  exact (sub_le_self _ (mul_nonneg (mul_nonneg dp (hazNN a.unit _ _ _ _)) a.unit.vp)).trans a.unit.vl

end
end BES.Greedy
end
