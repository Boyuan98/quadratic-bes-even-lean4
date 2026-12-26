module
public import GreedyRemove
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

variable {Z c a₀ b₀ : ℝ}

lemma singleTest (H : Board ι r k j) (x : ι) : H.Test ∅ {x} := by
  refine ⟨?_,?_,by simp⟩
  · simp [Board.Linear]
  intro i m
  rw [mem_singleton] at m
  subst i
  refine ⟨by simp,fun C c h s => ?_⟩
  have l := card_le_card s
  rw [card_erase_of_mem h] at l
  simp at l
  have := c.low
  omega

lemma expectedSize (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι))
    (br : Barrier H n μ G (buffer T) ε) (z : b₀ + ε*buffer T ≤ G.z) :
    Fintype.card ι * b₀ ≤ (base n r)*μ.E (fun M => (M.card:ℝ)) := by
  let f := fun i (M : Finset ι) => flag (({i} : Finset ι) ⊆ M)
  have y : (fun M : Finset ι => (M.card:ℝ)) = fun M => ∑ i, f i M := by
    funext M
    simpa only [f,singleton_subset_iff,filter_mem_eq_inter,univ_inter] using
      sumFlags univ (fun i => i ∈ M)
  rw [y,μ.sum,mul_sum]
  have e : ∀ i ∈ (univ : Finset ι), b₀ ≤ (base n r)*μ.E (f i) := by
    intro i _
    have l := br _ _ (singleTest H i)
    rw [deviation,probSubset,card_singleton,card_empty,paidEmpty,card_empty,
      zero_add,pow_one,pow_one,Aim.val,pow_zero,pow_zero,pow_one,mul_one,mul_one] at l
    change b₀ ≤ base n r*μ.prob (fun M => ({i} : Finset ι) ⊆ M)
    linarith [(abs_le.mp l).1]
  have u := sum_le_sum e
  rwa [sum_const,card_univ,nsmul_eq_mul] at u

lemma Board.Regular.extract (w : H.Regular n g h) (tp : 1 ≤ T)
    (span : (t:ℝ)*dt n ≤ T) (br : Barrier H n (w.walk t) G (buffer T) ε)
    (z : b₀ + ε*buffer T ≤ G.z)
    (supply : a₀*(n:ℝ)^2*base n r ≤ Fintype.card ι * b₀)
    (cheap : lossCap r k T*n < (a₀-c)*(n:ℝ)^2) :
    ∃ S, H.Indep S ∧ H.Wide S ∧ c*(n:ℝ)^2 < S.card := by
  let μ := w.walk t
  let u := fun M : Finset ι => (M.card:ℝ)
  have y := supply.trans (expectedSize H n μ br z)
  rw [mul_comm (base n r)] at y
  have l := le_of_mul_le_mul_right y (basePos w.pos r)
  have e := w.defectCost (w.bound span) tp
  by_contra! no
  have b : μ.E (fun M => u M - H.count M) ≤ c*(n:ℝ)^2 := by
    apply w.support
    intro M i
    obtain ⟨S,v,q,r⟩ := cleanUp i
    exact r.trans (no S v q)
  rw [μ.sub] at b
  unfold μ u at *
  linarith

/-- Quantitative input requested of the symmetric board: after rescaling by b₀,
    the number of candidates must dominate a₀ n² nʳ. -/
theorem matching (r k j : ℕ) (p : 1 ≤ j) (z : 0 < c)
    (ca : c < a₀) (ab : a₀ < b₀) (bt : b₀ < target j) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {α : Type} [DecidableEq α] [Fintype α]
      {H : Board α r k j} {g : ℕ} {h : ℕ → ℕ}, H.Regular n g h →
      a₀*(n:ℝ)^2*base n r ≤ Fintype.card α * b₀ →
      ∃ S, H.Indep S ∧ H.Wide S ∧ c*(n:ℝ)^2 < S.card := by
  obtain ⟨Z,l,u⟩ := exists_between bt
  have zp : 0 < Z := by linarith
  let T := budget r k j Z
  have tp : 1 ≤ T := budgetLo r k p zp u
  have bp : 0 < buffer T := by unfold buffer;linarith
  let ε := (Z-b₀)/buffer T
  have ep : 0 < ε := div_pos (sub_pos.mpr l) bp
  obtain ⟨A,x⟩ := reachLarge r k j zp u
  obtain ⟨B,y⟩ := uniform r k j tp ep
  obtain ⟨C,m⟩ := exists_nat_gt (lossCap r k T/(a₀-c))
  refine ⟨A+B+C,?_⟩
  intro n v α _ _ H g h w s
  obtain ⟨t,e,i,f⟩ := x n (by omega) w
  have br := y n (by omega) w t e i
  have q : b₀ + ε*buffer T ≤ (orbit n r k j g h t).z := by
    rw [show ε*buffer T = Z-b₀ from div_mul_cancel₀ _ bp.ne']
    linarith
  have np : 0 < (n:ℝ) := by exact_mod_cast w.pos
  apply w.extract tp e br q s
  have d : lossCap r k T/(a₀-c) < n := m.trans_le (by exact_mod_cast (show C ≤ n by omega))
  have r' := (div_lt_iff₀ (by linarith : 0 < a₀-c)).mp d
  linarith only [mul_lt_mul_of_pos_right r' np]

#print axioms matching

end
end BES.Greedy
end
