module
public import CopyRegular
public import GreedyMatching
@[expose] public section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n r k j q : ℕ} {X p U W : Finset ℕ} {P : System}
variable {i z : Copy X n} {C S : Finset (Copy X n)}

/-- A finite error bound, keeping the denominator n cleared throughout. -/
lemma missing (n s : ℕ) (l : s ≤ n) :
    n*n^s ≤ n*n.descFactorial s + s^2*n^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have e := ih (by omega)
    have f := Nat.descFactorial_le_pow n s
    have y := Nat.mul_le_mul_left (n*s) f
    have b : n*n*n.descFactorial s =
        n*((n-s)*n.descFactorial s)+n*s*n.descFactorial s := by
      calc
        _ = n*(n-s+s)*n.descFactorial s := by rw [Nat.sub_add_cancel (by omega)]
        _ = _ := by ring
    rw [Nat.descFactorial_succ,pow_succ]
    nlinarith only [Nat.mul_le_mul_left n e,y,b, Nat.zero_le (s*n*n^s), Nat.zero_le (n*n^s)]

variable {a b : ℝ}

lemma supplyLarge (r : ℕ) (p : 0 < a) (e : a < b) :
    ∃ N : ℕ, ∀ n ≥ N, a*(n:ℝ)^2*base n r ≤ (n.descFactorial (r+2):ℝ)*b := by
  let s := r+2
  have bp := p.trans e
  obtain ⟨N,u⟩ := exists_nat_gt ((s:ℝ)^2*b/(b-a))
  refine ⟨N+s,fun n l => ?_⟩
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by unfold s at l;omega)
  have q : (s:ℝ)^2*b/(b-a) ≤ n := u.le.trans (by exact_mod_cast (show N ≤ n by omega))
  have h := (div_le_iff₀ (sub_pos.mpr e)).mp q
  have v : (n:ℝ)*n^s ≤ n*(n.descFactorial s:ℝ)+(s:ℝ)^2*n^s :=
    by exact_mod_cast missing n s (by omega)
  have y : a*(n:ℝ)^2*base n r = a*n^s := by
    rw [base,show s=r+2 from rfl,pow_add]
    ring
  rw [y]
  apply le_of_mul_le_mul_left _ pos
  change (n:ℝ)*(a*n^s) ≤ n*((n.descFactorial s:ℝ)*b)
  linarith only [mul_le_mul_of_nonneg_right v bp.le,
    mul_le_mul_of_nonneg_right h (pow_nonneg pos.le s)]

open Filter

theorem Mold.pack (v : Mold X P r) (hk : 2 ≤ k) {c : ℝ}
    (p : 0 < c) (l : c < target P.card) :
    ∀ᶠ n : ℕ in atTop, ∃ M : Finset (Copy X n),
      (v.board k n).Indep M ∧ (v.board k n).Wide M ∧ c*(n:ℝ)^2 < M.card := by
  obtain ⟨a,ca,t⟩ := exists_between l
  obtain ⟨b,ab,bt⟩ := exists_between t
  obtain ⟨N,u⟩ := matching r k _ v.jp p ca ab bt
  obtain ⟨B,w⟩ := supplyLarge r (p.trans ca) ab
  filter_upwards [eventually_ge_atTop (r*k+2+N+B)] with n q
  obtain ⟨g,h,y⟩ := v.regular hk (show r*k+2 ≤ n by omega)
  apply u n (by omega) y
  rw [copyCard,v.size]
  exact w n (by omega)

#print axioms Mold.pack

end
end BES.Greedy
end
