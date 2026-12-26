module
public import TemplateArithmetic
public import TemplateFirst
public import Paper
public import TemplateRatios
public import TemplateSix
@[expose] public section
/-! Exact attainment, with the two counts of every extremal template. -/
namespace BES.Templates
open Finset Filter Topology Construct Seeds BES.Tree
open scoped Classical
noncomputable section
variable {k e p d : ℕ}

theorem firstTemplate (hk : 8 ≤ k) (ev : Even k) (dk : 12 ∣ k) :
    feasible k (2*D k+1) (6*D k+2) := by
  obtain ⟨a,p,q,_⟩ := construct (by omega : 4 ≤ k) ev (by omega : k ≤ 4*(k/4))
  have x := onNaturals a (card_pos.mp (by omega))
  rw [exactPayment (k:=k) (n:=k/4) (by omega) (by omega),p,q] at x
  exact x

lemma onlyTwelve (hk : 8 ≤ k) (ev : Even k) (f : feasible k e p)
    (opt : (e:ℝ)/(2*(p:ℝ)) = piBES k) : 12 ∣ k := by
  have pp : (0:ℝ) < p := by exact_mod_cast (positive (by omega) f).2
  obtain ⟨F,a,n,rfl,rfl⟩ := f
  obtain ⟨cases,h1,h2,_⟩ := branches11 k hk ev
  rcases cases with x|x|x
  · have b : 8*(F.card:ℝ) < 3*((pairs F (k/2)).card:ℝ) := by exact_mod_cast strict51 a hk ev n
    rw [h1 x,div_eq_div_iff (by positivity) (by norm_num)] at opt
    linarith
  · rw [h2 x,div_eq_div_iff (by positivity) (by norm_num)] at opt
    obtain ⟨m,rfl⟩ : 6 ∣ k := by omega
    have b : 11*(F.card:ℝ) < 4*((pairs F (6*m/2)).card:ℝ) := by
      exact_mod_cast strict62 a (by omega) n
    linarith
  exact x

theorem sizeCriterion (hk : 8 ≤ k) (ev : Even k) :
    (feasible k e p ∧ (e:ℝ)/(2*(p:ℝ)) = piBES k) ↔
    12 ∣ k ∧ ∃ t : ℕ, 1 ≤ t ∧ e = t*(2*D k+1) ∧ p = t*(6*D k+2) := by
  constructor
  · rintro ⟨h,opt⟩
    have dk := onlyTwelve hk ev h opt
    obtain ⟨a,b⟩ := positive (by omega) h
    rw [(branches11 k hk ev).2.2.2 dk,exactRatio b] at opt
    exact ⟨dk,proportional a opt⟩
  rintro ⟨dk,t,v,rfl,rfl⟩
  have h := scale (firstTemplate hk ev dk) t v
  refine ⟨h,?_⟩
  rw [(branches11 k hk ev).2.2.2 dk,exactRatio (positive (by omega) h).2]
  ring

theorem attained (hk : 8 ≤ k) (ev : Even k) :
    piBES k ∈ ratios k ↔ 12 ∣ k := by
  constructor
  · rintro ⟨e,p,f,opt⟩
    exact onlyTwelve hk ev f opt.symm
  intro dk
  obtain ⟨f,opt⟩ := (sizeCriterion (e:=2*D k+1) (p:=6*D k+2) hk ev).mpr
    ⟨dk,1,le_rfl,(one_mul _).symm,(one_mul _).symm⟩
  exact ⟨_,_,f,opt.symm⟩

end
end BES.Templates
end
