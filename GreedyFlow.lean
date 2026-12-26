module
public import GreedyStep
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

def gain (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) :=
  ∑ f ∈ Y, (mom H n μ (insert f X) (Y.erase f) - loss H n μ X (Y.erase f) f)

def drain (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) :=
  (∑ f, loss H n μ X Y f) / base n r

lemma enterProb (m : f ∈ Y) :
    μ.prob (H.enter X Y f) =
    μ.prob (H.Ready (insert f X) (Y.erase f)) - μ.prob (H.leave X (Y.erase f) f) := by
  unfold Law.prob
  rw [← μ.sub]
  apply congrArg μ.E
  ext S
  unfold Board.enter Board.leave flag
  split_ifs <;> first | ring1 | tauto

lemma Board.Regular.flow (w : H.Regular n g h) (μ : Law (Finset ι)) (X Y : Finset ι) :
    mom H n (w.tick μ) X Y = mom H n μ X Y + dt n * (gain H n μ X Y - drain H n μ X Y) := by
  have a : (∑ f, μ.prob (H.enter X Y f)) = ∑ f ∈ Y, μ.prob (H.enter X Y f) := by
    symm
    exact sum_subset (subset_univ _) (fun i _ z => μ.zero (fun _ v => z v.1))
  have pos := basePos w.pos r
  have z : gain H n μ X Y = (base n r)^Y.card / base n r * (∑ f ∈ Y, μ.prob (H.enter X Y f)) := by
    rw [gain,mul_sum]
    apply sum_congr rfl
    intro f m
    rw [mom,loss,enterProb m,← mul_sub,← card_erase_add_one m,pow_succ,mul_div_cancel_right₀ _ pos.ne']
  have d : drain H n μ X Y = (base n r)^Y.card * (∑ f, μ.prob (H.leave X Y f)) / base n r := by
    simp only [drain,loss,mul_sum]
  rw [mom,Board.Regular.tick,μ.next _ _ _ _ _ _ _ (H.changed X Y),a,z,d,mom]
  ring

lemma momNN (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) :
    0 ≤ mom H n μ X Y :=
  mul_nonneg (pow_nonneg (by unfold base; positivity) _) (μ.nonneg _)

lemma momLe (s : A ⊆ X) (Y : Finset ι) (μ : Law (Finset ι)) (H : Board ι r k j) (n : ℕ) :
    mom H n μ X Y ≤ mom H n μ A Y := by
  exact mul_le_mul_of_nonneg_left (μ.le fun _ t => ⟨t.1,fun _ u => t.2 _ (s u)⟩)
    (by unfold base; positivity)

lemma drainNN (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) :
    0 ≤ drain H n μ X Y :=
  div_nonneg (sum_nonneg (fun _ _ => lossNN _ _ _ _ _ _)) (by unfold base; positivity)

lemma powGrow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    x^m + y * (m * x^(m-1)) ≤ (x+y)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have u := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    rw [pow_succ, Nat.add_sub_cancel,Nat.cast_succ]
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel] at u
      have h : 0 ≤ y^2*((↑(m+1 : ℕ):ℝ)*x^m) := by positivity
      rw [pow_succ] at u ⊢
      rw [pow_succ (x+y) (m+1)]
      apply le_trans _ u
      linarith only [h]

def Cap (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (T : ℝ) : Prop :=
  ∀ Y, mom H n μ ∅ Y ≤ T^Y.card

lemma Cap.le (b : Cap H n μ T) (X Y : Finset ι) : mom H n μ X Y ≤ T^Y.card :=
  (momLe (empty_subset X) Y μ H n).trans (b Y)

lemma Board.Regular.cap (w : H.Regular n g h) (t : ℕ) : Cap H n (w.walk t) (t*dt n) := by
  have dp := dtPos w.pos
  induction t with
  | zero =>
    intro Y
    by_cases e : Y = ∅
    · subst Y
      simp [mom,Law.prob,walk,Law.atPoint,flag,Board.Ready]
    have a : ¬ H.Ready ∅ Y ∅ := fun m => e (subset_empty.mp m.1)
    simp only [mom,Law.prob,walk,Law.atPoint,offFlag a,mul_zero]
    positivity
  | succ t ih =>
    intro Y
    rw [walk,w.flow,Nat.cast_succ,add_mul,one_mul]
    apply le_trans _ (powGrow (by positivity) dp.le Y.card)
    apply add_le_add (ih Y)
    apply mul_le_mul_of_nonneg_left _ dp.le
    apply (sub_le_self _ (drainNN _ _ _ _ _)).trans
    have v : ∀ f ∈ Y, mom H n (w.walk t) (insert f ∅) (Y.erase f) -
        loss H n (w.walk t) ∅ (Y.erase f) f ≤ (t*dt n)^(Y.card-1) := by
      intro f m
      apply (sub_le_self _ (lossNN _ _ _ _ _ _)).trans
      rw [← card_erase_of_mem m]
      exact ih.le _ _
    have e := sum_le_sum v
    rwa [sum_const,nsmul_eq_mul] at e

lemma Board.Regular.bound (w : H.Regular n g h) (l : (t:ℝ)*dt n ≤ T) : Cap H n (w.walk t) T :=
  fun Y => (w.cap t Y).trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (dtPos w.pos).le) l _)

end
end BES.Greedy
end
