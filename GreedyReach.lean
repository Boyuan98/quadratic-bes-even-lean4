module
public import GreedyGuard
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

variable {Z : ℝ}

def budget (r k j : ℕ) (Z : ℝ) := Z / increment r k j Z + 1

lemma budgetLo (r k : ℕ) (p : 1 ≤ j) (z : 0 < Z) (l : Z < target j) :
    1 ≤ budget r k j Z := by
  have a := incrementPos r k p l
  unfold budget
  exact le_add_of_nonneg_left (by positivity)

lemma Board.Regular.prefix (w : H.Regular n g h)
    (l : Z < target j) (s : dt n ≤ target j - Z)
    (tiny : 2*speed r k j*dt n ≤ 1) (t : ℕ) :
    (∃ i ≤ t, Through n r k j g h i ∧ Z ≤ (orbit n r k j g h i).z) ∨
    (Through n r k j g h t ∧ Guard n r k j g (orbit n r k j g h t) ∧
      (t:ℝ)*dt n*increment r k j Z ≤ (orbit n r k j g h t).z) := by
  induction t with
  | zero =>
    right
    refine ⟨?_,guardZero _ _ _ _ _ _,by simp [orbit]⟩
    intro i m
    rw [Nat.eq_zero_of_le_zero m]
    exact (guardZero _ _ _ _ _ _).unit
  | succ t ih =>
    rcases ih with ⟨i,a,b,c⟩|⟨a,b,c⟩
    · exact .inl ⟨i,by omega,b,c⟩
    by_cases e : Z ≤ (orbit n r k j g h t).z
    · exact .inl ⟨t,by omega,a,e⟩
    have r' := w.protect b (by linarith) tiny
    right
    refine ⟨?_,r',?_⟩
    · intro i m
      rcases Nat.eq_or_lt_of_le m with rfl|v
      · exact r'.unit
      exact a _ (Nat.le_of_lt_succ v)
    have y := mul_le_mul_of_nonneg_left (w.fluxLower l b (le_of_not_ge e)) (dtPos w.pos).le
    rw [orbit,jump,Nat.cast_succ]
    dsimp only
    linarith

theorem reachLarge (r k j : ℕ) (z : 0 < Z) (l : Z < target j) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {α : Type} [DecidableEq α] [Fintype α]
      {H : Board α r k j} {g : ℕ} {h : ℕ → ℕ}, H.Regular n g h →
      ∃ t : ℕ, (t:ℝ)*dt n ≤ budget r k j Z ∧ Through n r k j g h t ∧
        Z ≤ (orbit n r k j g h t).z := by
  have p := speedLe r k j
  obtain ⟨A,a⟩ := smallDt (sub_pos.mpr l)
  obtain ⟨B,b⟩ := smallDt (show 0 < 1/(2*speed r k j) by positivity)
  refine ⟨A+B,?_⟩
  intro n m α _ _ H g h w
  have e := incrementPos r k H.jp l
  have d := dtPos w.pos
  have tiny := b n (by omega)
  rw [le_div_iff₀ (by positivity),mul_comm] at tiny
  let u := (Z / increment r k j Z) / dt n
  have up : 0 ≤ u := by unfold u;positivity
  let t := ⌈u⌉₊
  have lo : Z ≤ (t:ℝ)*dt n*increment r k j Z := by
    rw [← div_le_iff₀ e,← div_le_iff₀ d]
    exact Nat.le_ceil u
  have hi : (t:ℝ)*dt n ≤ budget r k j Z := by
    have v : (t:ℝ) < u+1 := Nat.ceil_lt_add_one up
    have y := mul_lt_mul_of_pos_right v d
    rw [add_mul,one_mul,show u*dt n=Z/increment r k j Z by unfold u;field_simp] at y
    exact y.le.trans (add_le_add le_rfl (dtLe w.pos))
  rcases w.prefix l (a n (by omega)) tiny t with ⟨i,v,s,r'⟩|⟨s,_,r'⟩
  · exact ⟨i,(mul_le_mul_of_nonneg_right (by exact_mod_cast v) d.le).trans hi,s,r'⟩
  exact ⟨t,hi,s,lo.trans r'⟩

end
end BES.Greedy
end
