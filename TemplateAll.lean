module
public import Revision
public import TemplateSmall
public import TemplateSup
@[expose] public section
/-! A separate consequence. It does not occur in the proof of the
    extremal theorem, which is independent of this file. -/
namespace BES.Templates
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {k e p : ℕ}

def counts (k : ℕ) : ℕ × ℕ :=
  if k = 2 then (1,3) else if k = 3 then (2,5) else
  if k = 4 then (7,18) else if k = 6 then (61,165) else (2*D k+1,6*D k+2)

theorem criterion (hk : 2 ≤ k) :
    optimum k e p ↔ (k=2 ∨ k=3 ∨ k=4 ∨ k=6 ∨ 12 ∣ k) ∧
       ∃ t : ℕ, 1 ≤ t ∧ e=t*(counts k).1 ∧ p=t*(counts k).2 := by
  by_cases a : k=2
  · subst k;simpa [counts] using (sizeTwo (e:=e) (p:=p))
  by_cases b : k=3
  · subst k;simpa [counts] using (sizeThree (e:=e) (p:=p))
  by_cases c : k=4
  · subst k;simpa [counts] using (sizeFour (e:=e) (p:=p))
  by_cases d : k=6
  · subst k;simpa [counts] using (sizeSix (e:=e) (p:=p))
  simp only [counts,a,b,c,d,ite_false,false_or]
  by_cases ev : 2 ∣ k
  · exact sizeCriterion (by omega) (even_iff_two_dvd.mpr ev)
  constructor
  · rintro ⟨f,x⟩
    exact ((oddStrict (by omega) ev f).ne x).elim
  rintro ⟨v,_⟩
  omega

theorem allParameters (hk : 2 ≤ k) :
    IsLUB (ratios k) (piBES k) ∧
    (piBES k ∈ ratios k ↔ k=2 ∨ k=3 ∨ k=4 ∨ k=6 ∨ 12 ∣ k) := by
  refine ⟨supremum hk,?_⟩
  constructor
  · rintro ⟨e,p,f,x⟩
    exact ((criterion (e:=e) (p:=p) hk).mp ⟨f,x.symm⟩).1
  intro h
  obtain ⟨f,opt⟩ := (criterion (e:=(counts k).1) (p:=(counts k).2) hk).mpr
    ⟨h,1,le_rfl,(one_mul _).symm,(one_mul _).symm⟩
  exact ⟨_,_,f,opt.symm⟩

theorem allDensities (hk : 2 ≤ k) :
    Tendsto (density k) atTop
      (𝓝 (if ¬ 2 ∣ k then 1/5 else if k=2 then 1/6 else
             if k=4 then 7/36 else if k=6 then 61/330 else answer k)) := by
  split
  next v => rw [← oddValue (by omega) v]; exact (theorem21 hk).1
  next v => exact allEven k hk (even_iff_two_dvd.mpr (not_not.mp v))

def factor (k : ℕ) : ℕ := if ¬ 2 ∣ k then 5 else if ¬ 3 ∣ k then 8 else 11

theorem gap (hk : 2 ≤ k) (miss : ¬(k=2 ∨ k=3 ∨ k=4 ∨ k=6 ∨ 12 ∣ k))
    (f : feasible k e p) :
    1/(2*(factor k:ℝ)*p) ≤ piBES k - (e:ℝ)/(2*p) ∧
    piBES k/((factor k:ℝ)*e+1) ≤ piBES k - (e:ℝ)/(2*p) := by
  have pp := (positive hk f).2
  obtain ⟨F,a,n,rfl,rfl⟩ := f
  by_cases ev : 2 ∣ k
  · have big : 8 ≤ k := by omega
    obtain ⟨cases,h1,h2,_⟩ := branches11 k big (even_iff_two_dvd.mpr ev)
    by_cases d : 3 ∣ k
    · rw [show factor k = 11 by simp [factor,ev,d]]
      obtain ⟨m,rfl⟩ : 6 ∣ k := by omega
      exact rounding pp (by decide) (strict62 a (by omega) n) (by rw [h2 (by omega)]; norm_num)
    rw [show factor k = 8 by simp [factor,ev,d]]
    exact rounding pp (by decide) (strict51 a big (even_iff_two_dvd.mpr ev) n)
      (by rw [h1 d]; norm_num)
  rw [show factor k = 5 by simp [factor,ev]]
  exact rounding pp (by decide) (strictOdd a (by omega) n) (by rw [oddValue (by omega) ev]; norm_num)

theorem unboundedSize (hk : 2 ≤ k) (miss : ¬(k=2 ∨ k=3 ∨ k=4 ∨ k=6 ∨ 12 ∣ k))
    {E P : ℕ → ℕ} (f : ∀ i, feasible k (E i) (P i))
    (lim : Tendsto (fun i => (E i:ℝ)/(2*P i)) atTop (𝓝 (piBES k))) :
    Tendsto E atTop atTop := by
  have pos : 0 < piBES k := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/6)
    (Construct.limitFloor hk)
  apply tendsto_atTop.2
  intro M
  have h : 0 < piBES k / ((factor k:ℝ)*M+1) := by positivity
  filter_upwards [(tendsto_order.mp lim).1 _ (sub_lt_self (piBES k) h)] with i t
  by_contra! lt
  have cap : (factor k:ℝ)*E i+1 ≤ (factor k:ℝ)*M+1 :=
    by gcongr
  have b := (div_le_div_of_nonneg_left pos.le (by positivity) cap).trans (gap hk miss (f i)).2
  change piBES k - piBES k / ((factor k:ℝ)*M+1) < (E i:ℝ)/(2*P i) at t
  linarith only [b,t]

/-- The limit, the extremal ratio and all possible pairs of counts at
    equality. The finite-system assertion has no extremality hypothesis. -/
theorem allFacts (hk : 2 ≤ k) :
    Tendsto (density k) atTop
      (𝓝 (if ¬ 2 ∣ k then 1/5 else if k=2 then 1/6 else
             if k=4 then 7/36 else if k=6 then 61/330 else answer k)) ∧
    IsLUB (ratios k) (piBES k) ∧
    (piBES k ∈ ratios k ↔ k=2 ∨ k=3 ∨ k=4 ∨ k=6 ∨ 12 ∣ k) ∧
    (∀ e p, feasible k e p → ¬(k=2 ∨ k=3 ∨ k=4 ∨ k=6 ∨ 12 ∣ k) →
       1/(2*(factor k:ℝ)*p) ≤ piBES k - (e:ℝ)/(2*p) ∧
       piBES k/((factor k:ℝ)*e+1) ≤ piBES k - (e:ℝ)/(2*p)) ∧
    (∀ E P : ℕ → ℕ, (∀ i, feasible k (E i) (P i)) →
       ¬(k=2 ∨ k=3 ∨ k=4 ∨ k=6 ∨ 12 ∣ k) →
       Tendsto (fun i => (E i:ℝ)/(2*P i)) atTop (𝓝 (piBES k)) →
       Tendsto E atTop atTop) ∧
    ∀ e p, optimum k e p ↔ (k=2 ∨ k=3 ∨ k=4 ∨ k=6 ∨ 12 ∣ k) ∧
       ∃ t : ℕ, 1 ≤ t ∧ e=t*(counts k).1 ∧ p=t*(counts k).2 :=
  ⟨allDensities hk, (allParameters hk).1, (allParameters hk).2,
    fun _ _ f n => gap hk n f, fun _ _ f n => unboundedSize hk n f, fun _ _ => criterion hk⟩

end
end BES.Templates
end
