module
public import GreedyVelocity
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

/-- First order difference with an explicit quadratic remainder.
    Both endpoint values are in the unit interval. -/
structure Jet (x y d a : ℝ) : Prop where
  xp : 0 ≤ x
  yp : 0 ≤ y
  xl : x ≤ 1
  yl : y ≤ 1
  diff : |y-x| ≤ a
  error : |y-x-d| ≤ a^2

section
variable {x y z u v f a b : ℝ}

lemma mulUnit (hx : 0 ≤ x) (lx : x ≤ 1) (ly : y ≤ 1) : x*y ≤ 1 :=
  (mul_le_of_le_one_right hx ly).trans lx

lemma Jet.mul (s : Jet x y z a) (t : Jet u v f b) :
    Jet (x*u) (y*v) (z*u+x*f) (a+b) := by
  have ha := (abs_nonneg _).trans s.diff
  have hb := (abs_nonneg _).trans t.diff
  refine ⟨mul_nonneg s.xp t.xp,mul_nonneg s.yp t.yp,mulUnit s.xp s.xl t.xl,
    mulUnit s.yp s.yl t.yl,?_,?_⟩
  · rw [show y*v-x*u = (y-x)*v+x*(v-u) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg s.xp,abs_of_nonneg t.yp]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) t.yl).trans s.diff)
      ((mul_le_of_le_one_left (abs_nonneg _) s.xl).trans t.diff)
  rw [show y*v-x*u-(z*u+x*f) = (y-x-z)*u+x*(v-u-f)+(y-x)*(v-u) by ring]
  have p : |(y-x-z)*u+x*(v-u-f)| ≤ a^2+b^2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg s.xp,abs_of_nonneg t.xp]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) t.xl).trans s.error)
      ((mul_le_of_le_one_left (abs_nonneg _) s.xl).trans t.error)
  have q : |(y-x)*(v-u)| ≤ a*b := by
    rw [abs_mul]
    exact mul_le_mul s.diff t.diff (abs_nonneg _) ha
  apply ((abs_add_le _ _).trans (add_le_add p q)).trans
  nlinarith

lemma Jet.pow (s : Jet x y z a) (m : ℕ) :
    Jet (x^m) (y^m) (m*x^(m-1)*z) (m*a) := by
  induction m with
  | zero => simp;constructor <;> norm_num
  | succ m ih =>
    have u := ih.mul s
    have e : (m:ℝ)*x^(m-1)*z*x+x^m*z = (↑(m+1:ℕ):ℝ)*x^((m+1)-1)*z := by
      cases m with
      | zero => simp
      | succ m => rw [Nat.add_sub_cancel,Nat.add_sub_cancel,pow_succ x m]; push_cast;ring
    rw [e,← pow_succ,← pow_succ] at u
    rw [show (↑(m+1:ℕ):ℝ)*a = (m:ℝ)*a+a by push_cast;ring]
    exact u

lemma basicJet (p : 0 ≤ x) (q : 0 ≤ y) (l : x ≤ 1) (m : y ≤ 1)
    (e : y = x+z) (u : |z| ≤ a) : Jet x y z a := by
  refine ⟨p,q,l,m,?_,?_⟩ <;> rw [e,add_sub_cancel_left]
  · exact u
  rw [sub_self,abs_zero]
  exact sq_nonneg _
end

def speed (r k j : ℕ) : ℝ := 1 + 2*j + (rows k).card*coeffMax r k
def haz (n r k : ℕ) (h : ℕ → ℕ) (G : Aim) :=
  ∑ q ∈ rows k, coeff n r h q * G.z^(q-2)
def flux (G : Aim) (j : ℕ) := G.w^j * G.v

lemma speedLe (r k j : ℕ) : 1 ≤ speed r k j := by
  have p := coeffMaxNN r k
  unfold speed
  have : 0 ≤ ((rows k).card:ℝ)*coeffMax r k := by positivity
  linarith [Nat.cast_nonneg (α:=ℝ) j]

lemma fluxNN (gu : G.Unit) (j : ℕ) : 0 ≤ flux G j :=
  mul_nonneg (pow_nonneg gu.wp _) gu.vp
lemma fluxLe (gu : G.Unit) (j : ℕ) : flux G j ≤ 1 :=
  mulUnit (pow_nonneg gu.wp _) (pow_le_one₀ gu.wp gu.wl) gu.vl
lemma hazNN (gu : G.Unit) (n r k : ℕ) (h : ℕ → ℕ) : 0 ≤ haz n r k h G :=
  sum_nonneg (fun _ _ => mul_nonneg (coeffNN _ _ _ _) (pow_nonneg gu.zp _))

lemma Board.Regular.hazLe (w : H.Regular n g h) (gu : G.Unit) :
    haz n r k h G ≤ speed r k j := by
  have v : ∀ q ∈ rows k, coeff n r h q * G.z^(q-2) ≤ coeffMax r k :=
    fun _ m => (mul_le_of_le_one_right (coeffNN _ _ _ _) (pow_le_one₀ gu.zp gu.zl)).trans (w.coeffLe m)
  have y := sum_le_sum v
  rw [sum_const,nsmul_eq_mul] at y
  apply y.trans
  unfold speed
  linarith [Nat.cast_nonneg (α:=ℝ) j]

lemma Board.Regular.rhoSpeed (w : H.Regular n g h) : rho n r g ≤ speed r k j := by
  have p := coeffMaxNN r k
  have : 0 ≤ ((rows k).card:ℝ)*coeffMax r k := by positivity
  unfold speed
  linarith [w.rhoLe]

def jump (n r k j g : ℕ) (h : ℕ → ℕ) (G : Aim) : Aim :=
  ⟨G.z+dt n*flux G j,G.w-dt n*flux G j*rho n r g,G.v-dt n*flux G j*haz n r k h G*G.v⟩

end
end BES.Greedy
end
