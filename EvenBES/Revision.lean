module
public import RevisionLift
public import RevisionMarked
public import RevisionChain
public import RevisionCosts
public import RevisionPaths
public import RevisionBoundary
public import RevisionBlocks
public import RevisionRestore
public import RevisionSix
public import RevisionSubsums
public import RevisionSparse
public import RevisionEight
public import RevisionSevenNames
@[expose] public section
/-! Alternative proof of the main statement via the common restoration
argument for Theorems 6.2 and 9.1 and the integer recurrence of Section 4.1.
The matching theorem is reused after a new counting and lifting argument.
The residual weights charge only the requests made in Section 10. -/
namespace BES.Revision
open Finset Filter Topology Construct
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G : Fam α} {k : ℕ}

lemma admBound (hk : 8 ≤ k) (ev : Even k) (a : Adm k G) :
    (G.card:ℝ) ≤ answer k * (V G).card^2 := by
  have b : 2*((V G).card.choose 2 : ℝ) ≤ ((V G).card:ℝ)^2 := by
    have z : 2*(V G).card.choose 2 ≤ (V G).card^2 := by
      rw [Nat.choose_two_right,pow_two]
      have u := Nat.mul_le_mul_left (V G).card (Nat.sub_le (V G).card 1)
      omega
    exact_mod_cast z
  by_cases nd : ¬ 3 ∣ k
  · have y : 8*G.card ≤ 3*(V G).card.choose 2 := by
      have := theorem51 a hk ev
      have := pcount G (k/2)
      omega
    have u : 8*(G.card:ℝ) ≤ 3*((V G).card.choose 2 : ℝ) := by exact_mod_cast y
    rw [show answer k = 3/16 by simp [answer,nd]]
    linarith
  by_cases x : k % 12 = 6
  · have y : 11*G.card ≤ 4*(V G).card.choose 2 := by
      obtain ⟨m,rfl⟩ : 6 ∣ k := by omega
      exact SixCase.allCases a (by omega)
    have u : 11*(G.card:ℝ) ≤ 4*((V G).card.choose 2 : ℝ) := by exact_mod_cast y
    rw [show answer k = 2/11 by simp [answer,nd,x]]
    linarith
  by_cases z : k = 12
  · subst k
    have u : 92*(G.card:ℝ) ≤ 31*((V G).card.choose 2 : ℝ) := by exact_mod_cast RowOne.theorem81 a
    have eq : D 12 = 15 := by decide +kernel
    rw [show answer 12 = 31/184 by norm_num [answer,eq]]
    linarith
  obtain ⟨j,e⟩ := ev
  obtain ⟨m,rfl⟩ : 12 ∣ k := by omega
  have l : 2 ≤ m := by omega
  obtain ⟨p,q⟩ := Ten.Model.coeffBounds m
  have y := Subsums.finite94 l p q (Sparse.light l) a
  have u : ((pairs G (12*m)).card:ℝ) ≤ ((V G).card.choose 2 : ℝ) := by
    exact_mod_cast pcount G (12*m)
  have eq : answer (12*m) = 1/(2*Ten.Model.coeff m) := by
    simp only [answer,ite_eq_right nd,ite_eq_right x]
    have nn := Nat.cast_nonneg (α:=ℝ) (D (12*m))
    rw [div_eq_div_iff (by linarith) (by linarith)]
    unfold Ten.Model.coeff
    have h : 2*(D (12*m):ℝ)+1 ≠ 0 := by linarith
    field_simp
    ring
  rw [eq,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < 2*Ten.Model.coeff m)]
  linarith

theorem revisedLower (k : ℕ) (hk : 8 ≤ k) (e : Even k) :
    ∀ b < answer k, ∀ᶠ n in atTop, b < density k n :=
  lowerFrom (fun _ v _ => Sampling.packing (by omega))
    (fun _ v _ _ => Sampling.lift32 (by omega) _)
    (fun _ v _ _ => Sampling.lift32 (by omega) _) k hk e

theorem revisedUpper (k : ℕ) (hk : 8 ≤ k) (e : Even k) :
    ∀ b > answer k, ∀ᶠ n in atTop, density k n < b :=
  fun _ l => eventuallyFrom (fun _ hn => envelopeFrom (by omega) (baseline k)
    (fun _ => admBound hk e) hn) l

theorem revisedLimit (k : ℕ) (hk : 8 ≤ k) (e : Even k) :
    Tendsto (density k) atTop (𝓝 (answer k)) :=
  tendsto_order.mpr ⟨revisedLower k hk e,revisedUpper k hk e⟩

/-- An independent, division-free formulation of the same extremal limit.
    No project-specific constant occurs in its statement. -/
theorem alternateStandalone :
    ∃! v : ℕ → ℤ × ℤ,
      (v 0 = (1,0) ∧ ∀ j, 1 ≤ j →
        let a : ℕ → ℤ := fun t =>
          let i := j-(t+1)
          (-1:ℤ)^t * (v i).1 * ((2*i*i+1-i).choose (t+1) : ℤ)
        v j = (∑ t ∈ range j, a t,
               ∑ t ∈ range j, (↑t+1) * a t)) ∧
      ∀ k : ℕ, 8 ≤ k → Even k → ∃ f : ℕ → ℕ,
        (∀ n, IsGreatest
          {m : ℕ | ∃ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = 3) ∧
            (∀ S ⊆ E, S.card = k → k+3 ≤ (S.biUnion id).card) ∧ E.card = m} (f n)) ∧
        let z := ∑ j ∈ range (k/4), (v (j+1)).2
        let L : ℝ := if ¬ 3 ∣ k then 3/16 else if k % 12 = 6 then 2/11
                     else (2*(z:ℝ)+1)/(12*(z:ℝ)+4)
        Tendsto (fun n : ℕ => (f n:ℝ)/(n:ℝ)^2) atTop (𝓝 L) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧
          ∀ n ≥ N, |(f n:ℝ)/(n:ℝ)^2 - L| < ε := by
  refine ⟨columns,⟨actualCounts,?_⟩,fun _ e => countsUnique e.1⟩
  intro k hk e
  refine ⟨fun n => paperMax n k,fun n => greatest n k (by omega),?_⟩
  have Dval : (∑ j ∈ range (k/4), (columns (j+1)).2) = (D k:ℤ) := by
    rw [sumD,Nat.cast_sum]
    rfl
  simp only [Dval,Int.cast_natCast,paperMax_eq]
  have result := revisedLimit k hk e
  refine ⟨result,?_⟩
  intro ε pos
  obtain ⟨d,u⟩ := tendsto_order.1 result
  obtain ⟨N,x⟩ := eventually_atTop.1
    ((d (answer k-ε) (by linarith)).and (u (answer k+ε) (by linarith)))
  refine ⟨N+1,by omega,?_⟩
  intro n hn
  change |density k n - answer k| < ε
  obtain ⟨v,w⟩ := x n (by omega)
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end
end BES.Revision
end
