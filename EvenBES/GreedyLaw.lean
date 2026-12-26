module
public import GreedyBoard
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

/-- A positive normalized functional suffices for all finite experiments. -/
structure Law (α : Type) where
  E : (α → ℝ) → ℝ
  mono : ∀ {u v}, (∀ s, u s ≤ v s) → E u ≤ E v
  add : ∀ u v, E (fun s => u s + v s) = E u + E v
  mul : ∀ c u, E (fun s => c * u s) = c * E u
  const : ∀ c, E (fun _ => c) = c

variable {α γ : Type} {μ : Law α} {a₁ a₂ : α → Prop}

def flag (P : Prop) : ℝ := if P then 1 else 0
@[simp] lemma onFlag {P : Prop} (h : P) : flag P = 1 := ite_eq_left h
@[simp] lemma offFlag {P : Prop} (h : ¬ P) : flag P = 0 := ite_eq_right h
lemma flagNonneg (P : Prop) : 0 ≤ flag P := by unfold flag;split <;> norm_num
lemma flagMono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases m : P
  · rw [onFlag m,onFlag (h m)]
  rw [offFlag m]
  exact flagNonneg _

def Law.atPoint (a : α) : Law α where
  E f := f a
  mono h := h _
  add _ _ := rfl
  mul _ _ := rfl
  const _ := rfl

def Law.prob (μ : Law α) (p : α → Prop) := μ.E (fun s => flag (p s))
lemma Law.nonneg (μ : Law α) (p : α → Prop) : 0 ≤ μ.prob p := by
  simpa only [Law.prob,μ.const] using μ.mono (u:=fun _ => 0) (v:=fun s => flag (p s)) (fun _ => flagNonneg _)
lemma Law.leOne (μ : Law α) (p : α → Prop) : μ.prob p ≤ 1 := by
  rw [← μ.const 1]
  apply μ.mono
  intro s
  unfold flag
  split <;> norm_num
lemma Law.le (μ : Law α) (h : ∀ s, a₁ s → a₂ s) : μ.prob a₁ ≤ μ.prob a₂ :=
  μ.mono fun s => flagMono (h s)
lemma Law.zero (μ : Law α) (h : ∀ s, ¬a₁ s) : μ.prob a₁ = 0 := by
  unfold Law.prob
  simp_rw [offFlag (h _)]
  exact μ.const 0

lemma Law.sum (μ : Law α) (S : Finset γ) (f : γ → α → ℝ) :
    μ.E (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, μ.E (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [μ.const]
  | @insert i T h ih =>
    simp only [sum_insert h,μ.add,ih]

lemma Law.sub (μ : Law α) (u v : α → ℝ) :
    μ.E (fun s => u s - v s) = μ.E u - μ.E v := by
  have y := μ.add u (fun s => (-1)*v s)
  rw [μ.mul] at y
  simpa only [neg_one_mul,sub_eq_add_neg] using y

lemma Law.cover (μ : Law α) (S : Finset γ) (f : γ → α → Prop)
    (h : ∀ s, a₁ s → ∃ i ∈ S, f i s) :
    μ.prob a₁ ≤ ∑ i ∈ S, μ.prob (f i) := by
  unfold Law.prob
  rw [← μ.sum S (fun i s => flag (f i s))]
  apply μ.mono
  intro s
  by_cases z : a₁ s
  · obtain ⟨i,t,u⟩ := h s z
    exact (flagMono (fun _ => u)).trans
      (single_le_sum (f:=fun i => flag (f i s)) (fun _ _ => flagNonneg _) t)
  rw [offFlag z]
  exact sum_nonneg (fun _ _ => flagNonneg _)

lemma Law.gap (μ : Law α) (s : α → Prop) (h : ∀ t, a₁ t → a₂ t ∨ s t) :
    μ.prob a₁ ≤ μ.prob a₂ + μ.prob s := by
  unfold Law.prob
  rw [← μ.add]
  apply μ.mono
  intro t
  by_cases z : a₁ t
  · rcases h t z with g|g
    · exact (flagMono (fun _ => g)).trans (le_add_of_nonneg_right (flagNonneg _))
    exact (flagMono (fun _ => g)).trans (le_add_of_nonneg_left (flagNonneg _))
  rw [offFlag z]
  exact add_nonneg (flagNonneg _) (flagNonneg _)

def Law.step (μ : Law α) (f : ι → α → α) (w : ℝ) (h : 0 ≤ w)
    (l : (Fintype.card ι:ℝ)*w ≤ 1) : Law α where
  E u := w*(∑ i, μ.E (fun s => u (f i s))) + (1-Fintype.card ι*w)*μ.E u
  mono {u v} z := add_le_add (mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => μ.mono (fun _ => z _)) h)
    (mul_le_mul_of_nonneg_left (μ.mono z) (sub_nonneg.mpr l))
  add u v := by simp only [μ.add,sum_add_distrib]; ring
  mul c u := by simp only [μ.mul,← mul_sum]; ring
  const c := by simp [μ.const];ring

lemma Law.next (μ : Law α) (f : ι → α → α) (w : ℝ) (h : 0 ≤ w)
    (l : (Fintype.card ι:ℝ)*w ≤ 1) (p : α → Prop)
    (enter leave : ι → α → Prop)
    (key : ∀ i s, flag (p (f i s)) - flag (p s) = flag (enter i s) - flag (leave i s)) :
    (μ.step f w h l).prob p = μ.prob p + w *
      ((∑ i, μ.prob (enter i)) - ∑ i, μ.prob (leave i)) := by
  have e : ∀ i, μ.prob (fun s => p (f i s)) - μ.prob p =
      μ.prob (enter i) - μ.prob (leave i) := by
    intro i
    unfold Law.prob
    rw [← μ.sub,← μ.sub]
    exact congrArg μ.E (funext (key i))
  have t := sum_congr (s₁:=univ) rfl (fun i _ => e i)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_sub_distrib] at t
  rw [← t]
  change w * (∑ i, μ.prob (fun s => p (f i s))) + (1-Fintype.card ι*w)*μ.prob p = _
  ring

end
end BES.Greedy
end
