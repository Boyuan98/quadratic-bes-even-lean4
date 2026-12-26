module
public import GreedyBarrier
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

def orbit (n r k j g : ℕ) (h : ℕ → ℕ) : ℕ → Aim
  | 0 => ⟨0,1,1⟩
  | t+1 => jump n r k j g h (orbit n r k j g h t)

def segment (r k j : ℕ) (T : ℝ) : ℝ := buffer T/(2*pace r k j T)

lemma segmentPos (r k j : ℕ) (tp : 1 ≤ T) : 0 < segment r k j T := by
  have p := pacePos r k j tp
  have u : 0 < T := by linarith
  unfold segment buffer;positivity

lemma smallDt {v : ℝ} (p : 0 < v) : ∃ N : ℕ, ∀ n ≥ N, dt n ≤ v := by
  obtain ⟨a,u⟩ := exists_nat_gt (1/v)
  refine ⟨a+1,fun n h => ?_⟩
  have l : (a:ℝ) < n := by exact_mod_cast h
  have r : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have y : 1/v ≤ (n:ℝ)^2 := (u.trans l).le.trans (by nlinarith)
  unfold dt
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ p,mul_comm] at y
  exact y

lemma Board.Regular.start (w : H.Regular n g h) (ep : 0 < ε) (tp : 1 ≤ T) :
    Barrier H n (w.walk 0) (orbit n r k j g h 0) (buffer T) ε := by
  intro X Y _
  have f : ∀ x, H.Free ∅ x := by
    intro x
    refine ⟨by simp,fun C c m s => ?_⟩
    have l := card_le_card s
    rw [card_empty,card_erase_of_mem m] at l
    have := c.low
    omega
  have p : 0 ≤ buffer T := by unfold buffer;linarith
  by_cases e : Y = ∅
  · subst Y
    simp [deviation,mom,orbit,walk,Law.prob,Law.atPoint,flag,Board.Ready,f,Aim.val]
    positivity
  have z : Y.card ≠ 0 := card_ne_zero.mpr (nonempty_iff_ne_empty.mpr e)
  have no : ¬ H.Ready X Y ∅ := fun v => e (subset_empty.mp v.1)
  simp only [deviation,mom,orbit,walk,Law.prob,Law.atPoint,offFlag no,mul_zero,Aim.val,
    zero_pow z,zero_mul,sub_zero,abs_zero]
  positivity

def Through (n r k j g : ℕ) (h : ℕ → ℕ) (t : ℕ) :=
  ∀ i ≤ t, (orbit n r k j g h i).Unit

lemma Through.restrict (u : Through n r k j g h t) (s : m ≤ t) :
    Through n r k j g h m := fun _ a => u _ (a.trans s)

lemma Board.Regular.interval (w : H.Regular n g h) (tp : 1 ≤ T) (ep : 0 < ε)
    (small : ∀ l : ℕ, residue r k j l T / n ≤ ε ∨ 1 ≤ ε*2^l)
    (initial : Barrier H n (w.walk a) (orbit n r k j g h a) (buffer T) ε)
    (dur : (b:ℝ)*dt n ≤ 2*segment r k j T)
    (total : ((a+b:ℕ):ℝ)*dt n ≤ T) (ok : Through n r k j g h (a+b)) :
    Barrier H n (w.walk (a+b)) (orbit n r k j g h (a+b))
      (buffer T + b*dt n*pace r k j T) ε := by
  have dp := dtPos w.pos
  have pp := pacePos r k j tp
  have hi : (b:ℝ)*dt n*pace r k j T ≤ buffer T := by
    have z : 2*segment r k j T = buffer T/pace r k j T := by
      unfold segment;field_simp
    rwa [z,le_div_iff₀ pp] at dur
  induction b with
  | zero => simpa using initial
  | succ b ih =>
    have d : (b:ℝ)*dt n ≤ (↑(b+1:ℕ):ℝ)*dt n :=
      mul_le_mul_of_nonneg_right (by simp) dp.le
    have u : ((a+b:ℕ):ℝ)*dt n ≤ T := by push_cast at total ⊢;linarith
    have h' := (mul_le_mul_of_nonneg_right d pp.le).trans hi
    have z := ih (d.trans dur) u (ok.restrict (by omega)) h'
    have q := w.advance (w.bound u) tp ep (ok _ (by omega))
      (show (jump n r k j g h (orbit n r k j g h (a+b))).Unit from ok _ le_rfl) small
      (le_add_of_nonneg_right (by positivity : 0 ≤ (b:ℝ)*dt n*pace r k j T))
      (by linarith) z (w.bound total)
    rw [show buffer T + ↑(b+1:ℕ)*dt n*pace r k j T =
      buffer T + b*dt n*pace r k j T + dt n*pace r k j T by push_cast;ring]
    exact q

end
end BES.Greedy
end
