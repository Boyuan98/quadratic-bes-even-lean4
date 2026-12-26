import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Order.LiminfLimsup

/-!
An alternative statement specified before the project is made available to Lean.
The forbidden configuration is expressed using the number of edges INSIDE
an arbitrary set of at most k+2 vertices. The vertex type need not be Fin n.
All definitions are given independently of the project.
-/
namespace Independent
open Finset Filter Topology
open scoped Classical

def vertexTest {α : Type} [DecidableEq α] (k : ℕ) (E : Finset (Finset α)) : Prop :=
  (∀ e ∈ E, e.card = 3) ∧
  ∀ U : Finset α, U.card ≤ k+2 → (E.filter fun e => e ⊆ U).card < k

def sizes (α : Type) [DecidableEq α] (k : ℕ) : Set ℕ :=
  {s | ∃ E : Finset (Finset α), vertexTest k E ∧ E.card = s}

def counts (F : ℕ → ℕ → ℕ) : Prop :=
  (∀ l, F 0 l = 0) ∧ (∀ j, F j 0 = 0) ∧
  (∀ l, F 1 l = if l = 1 then 1 else 0) ∧
  ∀ j, 1 ≤ j → ∀ m : ℕ, 1 ≤ m → (m:ℤ) * F (j+1) m =
    ∑ l ∈ Icc 1 j, ∑ i ∈ range 3,
      let n₂ := 4*(l.choose 2 : ℤ)
      let n₁ := 2*(l:ℤ)*(2*j+1-2*l)
      let n₀ := 2*(j:ℤ)*j-j+1-n₁-n₂
      if m+i = l+1 then (if i = 0 then n₀ else if i = 1 then n₁ else n₂)*F j l else 0

def total (F : ℕ → ℕ → ℕ) (k : ℕ) : ℕ := ∑ j ∈ Icc 1 (k/4), F j 1

/-- Simultaneous mathematical specification of the extremal function, its
    limits, all three branches, the small cases and the corollary. -/
def conclusions : Prop :=
  ∃! F : ℕ → ℕ → ℕ, counts F ∧ ∃ d : ℕ → ℝ,
    (∀ k : ℕ, 2 ≤ k → ∃ f : ℕ → ℕ,
      (∀ (α : Type) [Fintype α] [DecidableEq α],
        IsGreatest (sizes α k) (f (Fintype.card α))) ∧
      Tendsto (fun n : ℕ => (f n:ℝ)/(n:ℝ)^2) atTop (𝓝 (d k))) ∧
    d 2 = 1/6 ∧ d 4 = 7/36 ∧ d 6 = 61/330 ∧
    (∀ k : ℕ, 8 ≤ k → 2 ∣ k →
      (¬ 3 ∣ k ∨ k % 12 = 6 ∨ 12 ∣ k) ∧
      (¬ 3 ∣ k → d k = 3/16) ∧
      (k % 12 = 6 → d k = 2/11) ∧
      (12 ∣ k → d k = (2*(total F k:ℝ)+1)/(12*(total F k:ℝ)+4))) ∧
    (∀ m : ℕ, 1 ≤ m →
      d (12*m) - 1/6 = 1/(36*(total F (12*m):ℝ)+12) ∧
      ∃ R : ℝ, |R| ≤ 15*((12*m:ℕ):ℝ) ∧
        d (12*m) - 1/6 = Real.exp (-(((12*m:ℕ):ℝ)/4*Real.log ((12*m:ℕ):ℝ)) + R)) ∧
    (∀ a b : ℕ, 1 ≤ a → a < b → d (12*b) < d (12*a)) ∧
    Tendsto (fun m : ℕ => d (12*m)) atTop (𝓝 (1/6)) ∧
    (∀ x : ℝ, (∃ s : ℕ → ℕ, StrictMono s ∧ (∀ i, 2 ∣ s i) ∧
      Tendsto (fun i => d (s i)) atTop (𝓝 x)) ↔ x = 1/6 ∨ x = 2/11 ∨ x = 3/16)

#print vertexTest
#print sizes
#print counts
#print total
#print conclusions

/-- The recurrence with h in the interval 1,...,j. The formula
    for places also gives 1 when the remaining ideal is empty. -/
def places (i : ℕ) := (2*i+3).choose 2 - (6*i+2)

def signed (v : ℕ → ℤ × ℤ) : Prop :=
  v 0 = (1,0) ∧ ∀ j, 1 ≤ j →
    let a : ℕ → ℤ := fun h => (-1:ℤ)^(h-1) * (v (j-h)).1 *
      ((places (j-h)).choose h : ℤ)
    v j = (∑ h ∈ Icc 1 j, a h, ∑ h ∈ Icc 1 j, (h:ℤ) * a h)

def revised : Prop :=
  ∃! v : ℕ → ℤ × ℤ, signed v ∧
    (∀ F, counts F → ∀ j, (v j).2 = (F j 1:ℤ)) ∧
    ∀ k : ℕ, 8 ≤ k → 2 ∣ k → ∃ f : ℕ → ℕ,
      (∀ (α : Type) [Fintype α] [DecidableEq α],
        IsGreatest (sizes α k) (f (Fintype.card α))) ∧
      let z := ∑ j ∈ Icc 1 (k/4), (v j).2
      let L : ℝ := if ¬ 3 ∣ k then 3/16 else if k % 12 = 6 then 2/11
        else (2*(z:ℝ)+1)/(12*(z:ℝ)+4)
      Tendsto (fun n : ℕ => (f n:ℝ)/(n:ℝ)^2) atTop (𝓝 L)

#print places
#print signed
#print revised

/-! The optional supplement. Count edges in small vertex sets, and
    count a pair if adjoining it to the vertices of a small family
    still gives at most two more vertices than edges. -/
def admissible (k : ℕ) (E : Finset (Finset ℕ)) : Prop :=
  vertexTest k E ∧ ∀ j, 1 ≤ j → j < k → ∀ U : Finset ℕ, U.card ≤ j+1 →
    (E.filter fun e => e ⊆ U).card < j

noncomputable def required (k : ℕ) (E : Finset (Finset ℕ)) :=
  ((E.biUnion id).powersetCard 2).filter fun p =>
    ∃ S ⊆ E, S.Nonempty ∧ S.card ≤ k/2 ∧ (S.biUnion id ∪ p).card ≤ S.card+2

def possible (k e p : ℕ) : Prop :=
  ∃ E, admissible k E ∧ E.Nonempty ∧ E.card = e ∧ (required k E).card = p

def values (k : ℕ) : Set ℝ :=
  {x | ∃ e p, possible k e p ∧ x = (e:ℝ)/(2*(p:ℝ))}

noncomputable def limitValue (F : ℕ → ℕ → ℕ) (k : ℕ) : ℝ :=
  if ¬ 2 ∣ k then 1/5 else if k=2 then 1/6 else if k=4 then 7/36 else
  if k=6 then 61/330 else if ¬ 3 ∣ k then 3/16 else if k%12=6 then 2/11
  else (2*(total F k:ℝ)+1)/(12*(total F k:ℝ)+4)

def primitive (F : ℕ → ℕ → ℕ) (k : ℕ) : ℕ × ℕ :=
  if k=2 then (1,3) else if k=3 then (2,5) else if k=4 then (7,18) else
  if k=6 then (61,165) else (2*total F k+1,6*total F k+2)

def factor (k : ℕ) : ℕ := if ¬ 2 ∣ k then 5 else if ¬ 3 ∣ k then 8 else 11

def finiteTemplates : Prop :=
  ∃! F : ℕ → ℕ → ℕ, counts F ∧ ∀ k : ℕ, 2 ≤ k → ∃ f : ℕ → ℕ,
    (∀ (α : Type) [Fintype α] [DecidableEq α],
      IsGreatest (sizes α k) (f (Fintype.card α))) ∧
    Tendsto (fun n : ℕ => (f n:ℝ)/(n:ℝ)^2) atTop (𝓝 (limitValue F k)) ∧
    IsLUB (values k) (limitValue F k) ∧
    (limitValue F k ∈ values k ↔ k=2 ∨ k=3 ∨ k=4 ∨ k=6 ∨ 12 ∣ k) ∧
    (∀ e p, possible k e p → ¬(k=2 ∨ k=3 ∨ k=4 ∨ k=6 ∨ 12 ∣ k) →
       1/(2*(factor k:ℝ)*p) ≤ Independent.limitValue F k - (e:ℝ)/(2*p) ∧
       Independent.limitValue F k/((factor k:ℝ)*e+1) ≤ Independent.limitValue F k - (e:ℝ)/(2*p)) ∧
    (∀ E P : ℕ → ℕ, (∀ i, possible k (E i) (P i)) →
       ¬(k=2 ∨ k=3 ∨ k=4 ∨ k=6 ∨ 12 ∣ k) →
       Tendsto (fun i => (E i:ℝ)/(2*P i)) atTop (𝓝 (Independent.limitValue F k)) →
       Tendsto E atTop atTop) ∧
    ∀ e p, (possible k e p ∧ (e:ℝ)/(2*(p:ℝ)) = limitValue F k) ↔
      (k=2 ∨ k=3 ∨ k=4 ∨ k=6 ∨ 12 ∣ k) ∧
      ∃ t : ℕ, 1 ≤ t ∧ e=t*(primitive F k).1 ∧ p=t*(primitive F k).2

#print admissible
#print required
#print possible
#print values
#print limitValue
#print primitive
#print factor
#print finiteTemplates

end Independent
