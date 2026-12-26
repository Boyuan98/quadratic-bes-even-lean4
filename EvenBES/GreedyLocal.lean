module
public import GreedyTaylor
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

def residue (r k j l : ℕ) (T : ℝ) := bias r k j l T + remainder r k j l
lemma residueNN (r k j l : ℕ) (z : 0 ≤ T) : 0 ≤ residue r k j l T :=
  add_nonneg (biasNN r k j l z) (sq_nonneg _)

def deviation (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (G : Aim) (X Y : Finset ι) :=
  |mom H n μ X Y - G.val X.card Y.card (H.paid X).card|

lemma Board.Regular.localError (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (ep : 0 ≤ ε) (gu : G.Unit) (gn : (jump n r k j g h G).Unit)
    (cl : Close H n μ G (l+k) ε) (t : H.Test X Y) (s : X.card+Y.card ≤ l) :
    deviation H n (w.tick μ) (jump n r k j g h G) X Y ≤ deviation H n μ G X Y +
      dt n*(l*amp r k j*ε + residue r k j l T / n) := by
  have a := w.velocity cap tp ep gu cl t s
  have b := w.taylor gu gn _ _ _ s
    ((paidUpper H X).trans (Nat.mul_le_mul_right j (Nat.le_of_add_right_le s)))
  have d := mul_le_mul_of_nonneg_left a (dtPos w.pos).le
  rw [← abs_of_pos (dtPos w.pos)] at d
  rw [← abs_mul,abs_of_pos (dtPos w.pos)] at d
  unfold deviation
  rw [w.flow,residue,add_div]
  generalize mom H n μ X Y = M
  generalize G.val X.card Y.card (H.paid X).card = V at *
  have u := abs_le.mp b
  have z := abs_le.mp d
  exact abs_le.mpr ⟨by linarith [neg_le_abs (M-V)],by linarith [le_abs_self (M-V)]⟩

lemma deviationZero (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (G : Aim) :
    deviation H n μ G ∅ ∅ = 0 := by
  simp [deviation,mom,Aim.val,Law.prob,Board.Ready,flag,μ.const]

lemma deviationTriv (cap : Cap H n μ T) (tp : 1 ≤ T) (gu : G.Unit) (X Y : Finset ι) :
    deviation H n μ G X Y ≤ T^(X.card+Y.card) :=
  absCap (momNN _ _ _ _ _) (gu.nn _ _ _) ((cap.le _ _).trans (pow_le_pow_right₀ tp (by omega)))
    ((gu.le _ _ _).trans (one_le_pow₀ tp))

def Barrier (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (G : Aim) (R ε : ℝ) :=
  ∀ X Y, H.Test X Y → deviation H n μ G X Y ≤ ε*R^(X.card+Y.card)

variable {R : ℝ}

lemma Barrier.close (p : Barrier H n μ G R ε) (u : 1 ≤ R) (e : 0 ≤ ε) (l : ℕ) :
    Close H n μ G l (ε*R^l) :=
  fun _ _ t s => (p _ _ t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u s) e)

def buffer (T : ℝ) := 4*T
def pace (r k j : ℕ) (T : ℝ) := amp r k j * (2*buffer T)^(k+1)+1

lemma pacePos (r k j : ℕ) (tp : 1 ≤ T) : 0 < pace r k j T := by
  have := ampNN r k j
  have p : 0 < T := by linarith
  unfold pace buffer; positivity

lemma expandBarrier {d : ℝ} (p : 0 ≤ d) (e : 0 < ε) (pos : 1 ≤ l)
    (lo : 1 ≤ R) (hi : R ≤ 2*buffer T) :
    ε*R^l + d*(l*amp r k j*(ε*R^(l+k))+ε) ≤ ε*(R+d*pace r k j T)^l := by
  have rp : 0 ≤ R := by linarith
  have tp : 1 ≤ (l:ℝ) := by exact_mod_cast pos
  have a := ampNN r k j
  have b : 0 ≤ pace r k j T := by
    have : 0 ≤ 2*buffer T := rp.trans hi
    unfold pace; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (powGrow rp (mul_nonneg p b) l) e.le)
  rw [mul_add ε]
  apply add_le_add le_rfl
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp hi (k+1)) a
  have v := mul_le_mul_of_nonneg_left u (show 0 ≤ (l:ℝ)*R^(l-1) by positivity)
  have w : 1 ≤ (l:ℝ)*R^(l-1) := one_le_mul_of_one_le_of_one_le tp (one_le_pow₀ lo)
  have z : (l:ℝ)*amp r k j*R^(l+k)+1 ≤ pace r k j T*((l:ℝ)*R^(l-1)) := by
    unfold pace
    rw [show l+k = (l-1)+(k+1) by omega,pow_add]
    linarith only [v,w]
  linarith only [mul_le_mul_of_nonneg_left z (show 0 ≤ d*ε by positivity)]

end
end BES.Greedy
end
