module
public import AvoidUpper
@[expose] public section
namespace BES.Construct
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B E : Fam α} {X : Finset α} {i j k n m : ℕ}

theorem envelopeFrom {c : ℝ} (hk : 1 ≤ k) (p : 1/6 ≤ c)
    (upperAdm : ∀ H : Fam (Fin n), Adm k H → (H.card:ℝ) ≤ c*(V H).card^2) (hn : 1 ≤ n) :
    density k n ≤ c + (k:ℝ)/n := by
  have emp : Avoid k (∅ : Fam (Fin n)) := by
    refine ⟨by simp [Triple],fun S s eq => ?_⟩
    have := card_le_card s
    rw [card_empty] at this
    omega
  obtain ⟨H,h,e,_⟩ := attains emp
  have r := pruneBound p upperAdm h
  have v := card_le_card (subset_univ (V H))
  rw [card_univ,Fintype.card_fin] at v
  have l : ((V H).card:ℝ) ≤ n := by exact_mod_cast v
  have b := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) l 2
  have z := mul_le_mul_of_nonneg_left b (show 0 ≤ c by linarith)
  have y := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) k)
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold density
  rw [← e,div_le_iff₀ (pow_pos p 2),add_mul,show (k:ℝ)/n*(n:ℝ)^2 = (k:ℝ)*n by field_simp]
  linarith

theorem envelope (hk : 8 ≤ k) (ev : Even k) (hn : 1 ≤ n) :
    density k n ≤ answer k + (k:ℝ)/n :=
  envelopeFrom (by omega) (baseline k) (fun _ => maxAdmissible hk ev) hn

theorem eventuallyFrom {b : ℝ} (env : ∀ n : ℕ, 1 ≤ n → density k n ≤ b + (k:ℝ)/n)
    {c : ℝ} (l : b < c) :
    ∀ᶠ n in atTop, density k n < c := by
  have q : Tendsto (fun n : ℕ => b + (k:ℝ)/n) atTop (𝓝 (b)) := by
    simpa [div_eq_mul_inv] using
      (((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_mul (k:ℝ)).const_add (b))
  filter_upwards [eventually_ge_atTop 1,q.eventually (gt_mem_nhds l)] with n hn h
  exact (env n hn).trans_lt h

theorem eventuallyUpper (hk : 8 ≤ k) (ev : Even k) {c : ℝ} (l : answer k < c) :
    ∀ᶠ n in atTop, density k n < c :=
  eventuallyFrom (fun _ => envelope hk ev) l

theorem upper (hk : 8 ≤ k) (ev : Even k) :
    limsup (density k) atTop ≤ answer k := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c l
  apply limsup_le_of_le
  · apply isCoboundedUnder_le_of_le _ (x := (0 : ℝ))
    intro n
    exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  exact (eventuallyUpper hk ev l).mono (fun _ h => h.le)

def Lower (k : ℕ) (c : ℝ) := ∀ b < c, ∀ᶠ n in atTop, b < density k n

theorem equivalence : Theorem11 ↔ ∀ k, 8 ≤ k → Even k → Lower k (answer k) := by
  constructor
  · intro t k hk ev
    exact (tendsto_order.mp (t k hk ev)).1
  intro h k hk ev
  exact tendsto_order.mpr ⟨h k hk ev,fun _ => eventuallyUpper hk ev⟩

end
end BES.Construct
end
