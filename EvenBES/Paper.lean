module
public import Counterexample
public import NineTwelve
public import PaperIdeal
public import PaperSeed
public import PaperSmall
public import PaperWeight
public import SevenReal
public import SixGraph
@[expose] public section
namespace BES
open Finset Filter Topology Seeds Construct
open scoped Classical
noncomputable section
variable {k n m d β : ℕ}

theorem pi51 (h : 8 ≤ k) (e : Even k) : piBES k ≤ 3/16 := by
  obtain ⟨x,t,l⟩ := Growth.limit51 h e (reduction (by omega))
  exact (tendsto_nhds_unique (theorem21 (by omega : 2 ≤ k)).1 t).trans_le l

/-- Both estimates for the original extremum, without a limiting-density hypothesis. -/
theorem lower11 (k : ℕ) (h : 8 ≤ k) (e : Even k) :
    ∀ b < answer k, ∀ᶠ n in atTop, b < density k n :=
  lowerFrom (fun _ v _ => packAll (by omega))
    (fun _ v _ _ => lemma32 (by omega) _) (fun _ v _ _ => lemma32 (by omega) _) k h e

theorem upper11 (k : ℕ) (h : 8 ≤ k) (e : Even k) :
    ∀ b > answer k, ∀ᶠ n in atTop, density k n < b :=
  fun _ => eventuallyUpper h e

theorem squeeze11 (k : ℕ) (h : 8 ≤ k) (e : Even k) :
    Tendsto (density k) atTop (𝓝 (answer k)) :=
  tendsto_order.mpr ⟨lower11 k h e,upper11 k h e⟩

/-- The optimizing integer satisfies an independent maximum specification. -/
theorem greatest (n k : ℕ) (hk : 1 ≤ k) :
    IsGreatest
      {m : ℕ | ∃ E : Finset (Finset (Fin n)),
        (∀ e ∈ E, e.card = 3) ∧ (∀ S ⊆ E, S.card = k → k+3 ≤ (S.biUnion id).card) ∧
        E.card = m} (paperMax n k) := by
  have emp : Avoid k (∅ : Fam (Fin n)) := avoid_of_adm (admNil k) hk
  obtain ⟨G,a,t,u⟩ := attains emp
  rw [paperMax_eq,← t]
  constructor
  · refine ⟨G,a.1,fun S s e => ?_,rfl⟩
    have v := a.2 _ s e
    rw [e] at v
    exact v
  rintro _ ⟨E,w,b,rfl⟩
  exact u E ⟨w,fun S s e => by rw [e];exact b S s e⟩

/-- All three arithmetic cases are explicit, with no implicit fourth branch. -/
theorem branches11 (k : ℕ) (hk : 8 ≤ k) (e : Even k) :
    (¬ 3 ∣ k ∨ k % 12 = 6 ∨ 12 ∣ k) ∧
    (¬ 3 ∣ k → piBES k = 3/16) ∧
    (k % 12 = 6 → piBES k = 2/11) ∧
    (12 ∣ k → piBES k = (2*(D k:ℝ)+1)/(12*(D k:ℝ)+4)) := by
  rw [value11 k hk e]
  obtain ⟨i,t⟩ := e
  unfold answer
  split_ifs <;> refine ⟨by omega,?_,?_,?_⟩ <;> intro h <;> first | rfl | omega

/-- A standalone formulation of Theorem 1.1.  The recurrence is specified
    over the integers without truncated subtraction or division.  The maximum
    is over every family of distinct triples on Fin n, with only a k-edge test. -/
theorem theorem11Paper :
    ∃! F : ℕ → ℕ → ℕ, Rec.Recurrence41 F ∧
    ∀ k : ℕ, 8 ≤ k → Even k → ∃ f : ℕ → ℕ,
      (∀ n, IsGreatest
        {m : ℕ | ∃ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = 3) ∧
          (∀ S ⊆ E, S.card = k → k+3 ≤ (S.biUnion id).card) ∧ E.card = m} (f n)) ∧
      Tendsto (fun n : ℕ => (f n:ℝ)/(n:ℝ)^2) atTop
        (𝓝 (if ¬ 3 ∣ k then 3/16 else if k % 12 = 6 then 2/11
          else let z := ∑ j ∈ range (k/4), F (j+1) 1
               (2*(z:ℝ)+1)/(12*(z:ℝ)+4))) := by
  refine ⟨Rec.f,⟨Rec.satisfies,?_⟩,fun _ y => Rec.unique y.1⟩
  intro k h e
  refine ⟨fun n => paperMax n k,fun n => greatest n k (by omega),?_⟩
  simp only [paperMax_eq,← sumD]
  exact squeeze11 k h e

/-- The complete numerical statement, with no project-specific constant
    appearing in its type. The displayed recurrence uses signed integers.
    The final inequalities make the "all sufficiently large n" quantifier explicit. -/
theorem theorem11Standalone :
    ∃! F : ℕ → ℕ → ℕ,
      (∀ l, F 0 l = 0) ∧ (∀ j, F j 0 = 0) ∧
      (∀ l, F 1 l = if l = 1 then 1 else 0) ∧
      (∀ j, 1 ≤ j → ∀ m : ℕ, 1 ≤ m → (m:ℤ)*F (j+1) m =
        ∑ l ∈ Icc 1 j, ∑ i ∈ range 3,
          let n₂ := 4*(l.choose 2 : ℤ)
          let n₁ := 2*(l:ℤ)*(2*j+1-2*l)
          let n₀ := 2*(j:ℤ)*j-j+1-n₁-n₂
          if m+i = l+1 then (if i = 0 then n₀ else if i = 1 then n₁ else n₂)*F j l
          else 0) ∧
      ∀ k : ℕ, 8 ≤ k → Even k → ∃ f : ℕ → ℕ,
        (∀ n, IsGreatest
          {m : ℕ | ∃ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = 3) ∧
            (∀ S ⊆ E, S.card = k → k+3 ≤ (S.biUnion id).card) ∧ E.card = m} (f n)) ∧
        let D := ∑ j ∈ Icc 1 (k/4), F j 1
        let L : ℝ := if ¬ 3 ∣ k then 3/16 else if k % 12 = 6 then 2/11
                     else (2*(D:ℝ)+1)/(12*(D:ℝ)+4)
        Tendsto (fun n : ℕ => (f n:ℝ)/(n:ℝ)^2) atTop (𝓝 L) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧
          ∀ n ≥ N, |(f n:ℝ)/(n:ℝ)^2 - L| < ε := by
  obtain ⟨F,⟨a,b⟩,_⟩ := theorem11Paper
  refine ⟨F,⟨a.empty,a.sentinel,a.first,a.step,?_⟩,?_⟩
  · intro k h e
    obtain ⟨f,m,t⟩ := b k h e
    have shift : (∑ j ∈ range (k/4), F (j+1) 1) = ∑ j ∈ Icc 1 (k/4), F j 1 := by
      apply sum_bij (fun j _ => j+1)
      · intro j hj
        rw [mem_range] at hj
        rw [mem_Icc]
        omega
      · intro i _ j _ y
        omega
      · intro j hj
        rw [mem_Icc] at hj
        exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
      · exact fun _ _ => rfl
    refine ⟨f,m,?_⟩
    rw [← shift]
    refine ⟨t,?_⟩
    have tail {g : ℕ → ℝ} {l : ℝ} (s : Tendsto g atTop (𝓝 l)) (ε : ℝ) (p : 0 < ε) :
        ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, |g n - l| < ε := by
      obtain ⟨d,r⟩ := tendsto_order.mp s
      obtain ⟨N,x⟩ := eventually_atTop.1
        ((d (l-ε) (by linarith)).and (r (l+ε) (by linarith)))
      refine ⟨N+1,by omega,?_⟩
      intro n hn
      obtain ⟨y,z⟩ := x n (by omega)
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    exact tail t
  · rintro G ⟨z,s,f,t,_⟩
    exact (Rec.unique (F:=G) ⟨z,s,f,t⟩).trans (Rec.unique a).symm

#check @theorem11Standalone
#print axioms theorem11Standalone

#check @theorem11Paper
#print axioms theorem11Paper
#print axioms branches11
#print axioms lower11
#print axioms upper11
#print axioms squeeze11

end
end BES
end
