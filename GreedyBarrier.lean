module
public import GreedyLocal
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

variable {R : ℝ}

/-- The threshold is independent of the board and of its two degrees. -/
lemma finiteWindow (r k j : ℕ) (tp : 1 ≤ T) (ep : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n ∧ ∀ l : ℕ, residue r k j l T / n ≤ ε ∨ 1 ≤ ε*2^l := by
  obtain ⟨m,h⟩ := exists_nat_gt (1/ε)
  let S := ∑ l ∈ range m, residue r k j l T
  obtain ⟨a,b⟩ := exists_nat_gt (S/ε)
  refine ⟨a+1,fun n v => ⟨by omega,fun l => ?_⟩⟩
  by_cases t : l < m
  · left
    have c : residue r k j l T ≤ S :=
      single_le_sum (f:=fun z => residue r k j z T) (fun _ _ => residueNN _ _ _ _ (by linarith))
        (mem_range.mpr t)
    have d : (a:ℝ) < n := by exact_mod_cast v
    have u : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [div_le_iff₀ u,mul_comm]
    exact c.trans ((div_lt_iff₀ ep).mp (b.trans d)).le
  right
  have z : (m:ℝ) ≤ 2^l := by
    exact_mod_cast (show m ≤ 2^l from (not_lt.mp t).trans (Nat.lt_two_pow_self).le)
  rw [mul_comm]
  exact ((div_lt_iff₀ ep).mp (h.trans_le z)).le

lemma Board.Regular.advance (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (ep : 0 < ε) (gu : G.Unit) (gn : (jump n r k j g h G).Unit)
    (small : ∀ l : ℕ, residue r k j l T / n ≤ ε ∨ 1 ≤ ε*2^l)
    (lo : buffer T ≤ R) (hi : R ≤ 2*buffer T) (br : Barrier H n μ G R ε)
    (cap' : Cap H n (w.tick μ) T) :
    Barrier H n (w.tick μ) (jump n r k j g h G) (R+dt n*pace r k j T) ε := by
  intro X Y t
  let s := X.card+Y.card
  have rp : 1 ≤ R := by unfold buffer at lo; linarith
  have p := dtPos w.pos
  have a := pacePos r k j tp
  rcases small s with z|z
  · by_cases e : 1 ≤ s
    · have u := w.localError cap tp (show 0 ≤ ε*R^(s+k) by positivity) gu gn
        (br.close rp ep.le _) t (le_refl s)
      exact u.trans ((add_le_add (br _ _ t) (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl z) p.le)).trans (expandBarrier p.le ep e rp hi))
    unfold s at e
    have xe : X = ∅ := card_eq_zero.mp (by omega)
    have ye : Y = ∅ := card_eq_zero.mp (by omega)
    rw [xe,ye,deviationZero]
    positivity
  have b : 0 ≤ T := by linarith
  apply (deviationTriv cap' tp gn X Y).trans
  have u : 2*T ≤ R + dt n*pace r k j T := by
    unfold buffer at lo
    linarith [mul_nonneg p.le a.le]
  have c := mul_le_mul_of_nonneg_right z (pow_nonneg b s)
  rw [one_mul,mul_assoc,← mul_pow] at c
  exact c.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u _) ep.le)

lemma Barrier.reset (br : Barrier H n μ G R (ε^2)) (ep : 0 < ε)
    (cap : Cap H n μ T) (tp : 1 ≤ T) (gu : G.Unit) (lo : 0 ≤ R) (hi : R ≤ 2*buffer T) :
    Barrier H n μ G (buffer T) ε := by
  intro X Y t
  have d : 0 ≤ deviation H n μ G X Y := abs_nonneg _
  have p := mul_le_mul (br X Y t) (deviationTriv cap tp gu X Y) d (by positivity)
  have y : 0 ≤ T := by linarith
  have b : R*T ≤ (buffer T)^2 := by unfold buffer at *;nlinarith
  rw [mul_assoc,← mul_pow] at p
  have s := p.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg lo y) b _) (sq_nonneg _))
  rw [← pow_mul,mul_comm 2, pow_mul,← mul_pow] at s
  have nn : 0 ≤ ε*buffer T^(X.card+Y.card) := by unfold buffer;positivity
  nlinarith only [s,d,nn]

end
end BES.Greedy
end
