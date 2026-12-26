module
public import GreedyProduct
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

lemma jetSlope (n r k j g : ℕ) (h : ℕ → ℕ) (G : Aim) (x y u : ℕ) (jp : 1 ≤ j) :
    (y*G.z^(y-1)*(dt n*flux G j)*G.w^u +
      G.z^y*(u*G.w^(u-1)*(-(dt n*flux G j*rho n r g))))*G.v^x +
      (G.z^y*G.w^u)*(x*G.v^(x-1)*(-(dt n*flux G j*haz n r k h G*G.v))) =
    dt n*slope n r k j g h G x y u := by
  have a : (y*G.z^(y-1)*(dt n*flux G j)*G.w^u)*G.v^x =
      dt n*up G j x y u := by
    unfold up flux Aim.val
    rw [pow_add,pow_add]
    ring
  have b : (G.z^y*(u*G.w^(u-1)*(-(dt n*flux G j*rho n r g))))*G.v^x =
      -(dt n*(u*(rho n r g * G.val (x+1) y (u+(j-1))))) := by
    cases u with
    | zero => simp
    | succ u =>
      unfold flux Aim.val
      rw [Nat.add_sub_cancel,show u+1+(j-1)=u+j by omega,pow_add G.w,pow_succ G.v]
      ring
  have v : (∑ q ∈ rows k, coeff n r h q * G.val (x+1) (y+(q-2)) (u+j)) =
      haz n r k h G * G.val (x+1) y (u+j) := by
    rw [haz,sum_mul]
    apply sum_congr rfl
    intro q _
    unfold Aim.val
    rw [pow_add]
    ring
  have c : (G.z^y*G.w^u)*(x*G.v^(x-1)*(-(dt n*flux G j*haz n r k h G*G.v))) =
      -(dt n*(x*(haz n r k h G * G.val (x+1) y (u+j)))) := by
    cases x with
    | zero => simp
    | succ x =>
      unfold flux Aim.val
      rw [Nat.add_sub_cancel,pow_add G.w,pow_succ G.v (x+1),pow_succ G.v x]
      ring
  rw [slope,v,add_mul,a,b,c]
  ring

def remainder (r k j l : ℕ) := (((l:ℝ)+l+(l:ℝ)*j)*speed r k j)^2

lemma Board.Regular.taylor (w : H.Regular n g h) (gu : G.Unit)
    (gn : (jump n r k j g h G).Unit) (x y u : ℕ) (s : x+y ≤ l) (t : u ≤ l*j) :
    |(jump n r k j g h G).val x y u - G.val x y u - dt n*slope n r k j g h G x y u| ≤
      dt n*(remainder r k j l/n) := by
  let G' := jump n r k j g h G
  have dp := dtPos w.pos
  have fp := fluxNN gu j
  have fl := fluxLe gu j
  have sp := speedLe r k j
  have hp := hazNN gu n r k h
  have vp := gu.vp
  have rp := rhoNN n r g
  have a : Jet G.z G'.z (dt n*flux G j) (dt n*speed r k j) :=
    basicJet gu.zp gn.zp gu.zl gn.zl rfl (by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (fl.trans sp) dp.le)
  have b : Jet G.w G'.w (-(dt n*flux G j*rho n r g)) (dt n*speed r k j) := by
    apply basicJet gu.wp gn.wp gu.wl gn.wl (by rfl)
    rw [abs_neg,abs_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_of_le_one_right dp.le fl) w.rhoSpeed rp dp.le
  have c : Jet G.v G'.v (-(dt n*flux G j*haz n r k h G*G.v)) (dt n*speed r k j) := by
    apply basicJet gu.vp gn.vp gu.vl gn.vl (by rfl)
    rw [abs_neg,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) gu.vl).trans
      (mul_le_mul (mul_le_of_le_one_right dp.le fl) (w.hazLe gu) hp dp.le)
  have z := (((a.pow y).mul (b.pow u)).mul (c.pow x)).error
  rw [jetSlope _ _ _ _ _ _ _ _ _ _ H.jp] at z
  apply z.trans
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast w.pos
  have v : dt n ≤ 1/(n:ℝ) := one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have r' : (y:ℝ)+u+x ≤ (l:ℝ)+l+(l:ℝ)*j := by
    exact_mod_cast (show y+u+x ≤ l+l+l*j by omega)
  have d := mul_le_mul_of_nonneg_right r' (show 0 ≤ dt n*speed r k j by positivity)
  simp only [add_mul] at d
  apply (pow_le_pow_left₀ (by positivity) d 2).trans
  have e := mul_le_mul_of_nonneg_left v (show 0 ≤ dt n*remainder r k j l by unfold remainder;positivity)
  unfold remainder at *
  convert e using 1 <;> ring

end
end BES.Greedy
end
