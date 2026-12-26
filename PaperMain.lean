module
public import PaperLower
@[expose] public section
namespace BES
open Finset Filter Topology Seeds Construct
open scoped Classical
noncomputable section
variable {k n m d β : ℕ}

theorem theorem11 (k : ℕ) (hk : 8 ≤ k) (e : Even k) :
    Tendsto (density k) atTop (𝓝 (answer k)) := direct k hk e

theorem theorem11Explicit (k : ℕ) (hk : 8 ≤ k) (e : Even k) :
    Tendsto (fun n : ℕ => (extremum n (Avoid k) : ℝ)/(n:ℝ)^2) atTop
      (𝓝 (if ¬ 3 ∣ k then 3/16 else if k % 12 = 6 then 2/11
        else (2*(D k:ℝ)+1)/(12*(D k:ℝ)+4))) := theorem11 k hk e

theorem statementVerified : BES.Theorem11 := theorem11

theorem value11 (k : ℕ) (hk : 8 ≤ k) (e : Even k) :
    piBES k = answer k := limitEq hk e

theorem both11 (k : ℕ) (hk : 8 ≤ k) (e : Even k) :
    Tendsto (density k) atTop (𝓝 (answer k)) ∧
    Tendsto (admDensity k) atTop (𝓝 (answer k)) := by
  rw [← limitEq hk e]
  exact limitBoth (by omega)

theorem atTwelve (hm : 1 ≤ m) : piBES (12*m) =
    (2*(D (12*m):ℝ)+1)/(12*(D (12*m):ℝ)+4) := by
  rw [value11 _ (by omega) ⟨6*m,by omega⟩]
  unfold answer
  split_ifs <;> first | rfl | omega

theorem error12 (hm : 1 ≤ m) :
    piBES (12*m) - 1/6 = 1/(36*(D (12*m):ℝ)+12) := by
  rw [atTwelve hm,gain]

/-- An explicit absolute bound in place of O(k) in the exponent. -/
theorem corollary12Rate (hm : 1 ≤ m) :
    ∃ R : ℝ, |R| ≤ 15*((12*m:ℕ):ℝ) ∧
    piBES (12*m) - 1/6 =
      Real.exp (-(((12*m:ℕ):ℝ)/4*Real.log ((12*m:ℕ):ℝ)) + R) := by
  let u := piBES (12*m) - 1/6
  have pos : 0 < u := by unfold u;rw [error12 hm];positivity
  refine ⟨Real.log u + ((12*m:ℕ):ℝ)/4*Real.log ((12*m:ℕ):ℝ),?_,?_⟩
  · unfold u
    rw [value11 _ (by omega) ⟨6*m,by omega⟩]
    exact Rec.candidateRate m hm
  rw [show ∀ a b : ℝ, -a+(b+a)=b by intros;ring,Real.exp_log pos]

theorem multiplesLimit : Tendsto (fun m => piBES (12*m)) atTop (𝓝 (1/6)) := by
  apply Rec.candidateLimit.congr'
  filter_upwards [eventually_ge_atTop 1] with m h
  exact (value11 _ (by omega) ⟨6*m,by omega⟩).symm

lemma alongEven {f : ℕ → ℕ} (h : Tendsto f atTop atTop) (e : ∀ i, Even (f i)) :
    (fun i => piBES (f i)) =ᶠ[atTop] (fun i => answer (f i)) := by
  filter_upwards [h.eventually (eventually_ge_atTop 8)] with i y
  exact value11 _ y (e i)

theorem corollary12 (x : ℝ) :
    (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, Even (f i)) ∧
      Tendsto (fun i => piBES (f i)) atTop (𝓝 x)) ↔
    x = 1/6 ∨ x = 2/11 ∨ x = 3/16 := by
  rw [← Rec.evenLimits]
  constructor
  · rintro ⟨f,u,e,t⟩
    have h := u.tendsto_atTop
    exact ⟨f,h,e,t.congr' (alongEven h e)⟩
  rintro ⟨f,h,e,t⟩
  obtain ⟨g,u,w⟩ := strictMono_subseq_of_tendsto_atTop h
  exact ⟨f ∘ g,w,fun i => e _,(t.congr' (alongEven h e).symm).comp u.tendsto_atTop⟩

#check @theorem11Explicit
#print axioms theorem11Explicit
#print axioms statementVerified
#print axioms both11
#print axioms corollary12Rate
#print axioms corollary12

end
end BES
end
