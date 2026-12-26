module
public import GreedyOrbit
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

lemma splitTime {d b s : ℝ} (p : 0 < d) (v : 0 ≤ b) (u : d ≤ s) (z : (t:ℝ)*d ≤ b+s) :
    ∃ a l : ℕ, t = a+l ∧ (a:ℝ)*d ≤ b ∧ (l:ℝ)*d ≤ 2*s := by
  have w : ∀ t : ℕ, ∃ a l : ℕ, t = a+l ∧ (a:ℝ)*d ≤ b ∧ (l = 0 ∨ b < ((a:ℝ)+1)*d) := by
    intro n
    induction n with
    | zero => exact ⟨0,0,rfl,by simpa using v,Or.inl rfl⟩
    | succ n ih =>
      obtain ⟨a,l,e,g,y⟩ := ih
      by_cases h : ((n+1:ℕ):ℝ)*d ≤ b
      · exact ⟨_,0,rfl,h,.inl rfl⟩
      refine ⟨a,l+1,by omega,g,.inr ?_⟩
      rcases y with rfl|o
      · simpa [e] using lt_of_not_ge h
      exact o
  obtain ⟨a,l,e,g,y⟩ := w t
  refine ⟨a,l,e,g,?_⟩
  rw [e,Nat.cast_add] at z
  rcases y with rfl|o <;> push_cast <;> linarith

def ApproxAt (r k j n : ℕ) (T ε : ℝ) :=
  ∀ {α : Type} [DecidableEq α] [Fintype α] {H : Board α r k j} {g : ℕ} {h : ℕ → ℕ}
    (w : H.Regular n g h) (t : ℕ), (t:ℝ)*dt n ≤ T → Through n r k j g h t →
    Barrier H n (w.walk t) (orbit n r k j g h t) (buffer T) ε

theorem shortUniform (r k j : ℕ) (tp : 1 ≤ T) (ep : 0 < ε) (a : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {α : Type} [DecidableEq α] [Fintype α]
      {H : Board α r k j} {g : ℕ} {h : ℕ → ℕ} (w : H.Regular n g h) (t : ℕ),
      (t:ℝ)*dt n ≤ T → Through n r k j g h t → (t:ℝ)*dt n ≤ a*segment r k j T →
      Barrier H n (w.walk t) (orbit n r k j g h t) (buffer T) ε := by
  induction a generalizing ε with
  | zero =>
    refine ⟨0,?_⟩
    intro n _ α _ _ H g h w t _ _ y
    rw [Nat.cast_zero,zero_mul] at y
    have pos := dtPos w.pos
    have z : t = 0 := by
      by_contra! l
      have t' : 0 < (t:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero l
      exact (not_lt_of_ge y) (mul_pos t' pos)
    subst t
    exact w.start ep tp
  | succ a ih =>
    have sp := segmentPos r k j tp
    have z : 0 < ε^2 := by positivity
    obtain ⟨N,i⟩ := ih z
    obtain ⟨L,l⟩ := finiteWindow r k j tp z
    obtain ⟨M,m⟩ := smallDt sp
    refine ⟨N+L+M,?_⟩
    intro n v α _ _ H g h w t tot ok y
    rw [Nat.cast_succ,add_mul,one_mul] at y
    have p := dtPos w.pos
    obtain ⟨u,b,e,f,g'⟩ := splitTime p (by positivity) (m n (by omega)) y
    subst t
    have u' : (u:ℝ)*dt n ≤ T := by
      rw [Nat.cast_add] at tot
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) p.le]
    have start := i n (by omega) w u u' (ok.restrict (by omega)) f
    have s := w.interval tp z (l n (by omega)).2 start g' tot ok
    have pp := pacePos r k j tp
    have bp : 0 < buffer T := by unfold buffer;linarith
    apply s.reset ep (w.bound tot) tp (ok _ le_rfl) (by positivity)
    have e : 2*segment r k j T = buffer T / pace r k j T := by
      unfold segment;field_simp
    rw [e,le_div_iff₀ pp] at g'
    linarith

theorem uniform (r k j : ℕ) (tp : 1 ≤ T) (ep : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ApproxAt r k j n T ε := by
  have s := segmentPos r k j tp
  obtain ⟨a,p⟩ := exists_nat_gt (T/segment r k j T)
  obtain ⟨N,y⟩ := shortUniform r k j tp ep a
  refine ⟨N,?_⟩
  intro n u α _ _ H g h w t tot ok
  exact y n u w t tot ok (tot.trans ((div_lt_iff₀ s).mp p).le)

end
end BES.Greedy
end
