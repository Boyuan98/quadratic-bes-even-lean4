module
public import Lemma82
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section
open Finset Filter Topology
open scoped Classical
namespace BES
variable {α : Type} [DecidableEq α] {G F : Fam α} {k : ℕ}

def Avoid (k : ℕ) (G : Fam α) : Prop :=
  Triple G ∧ ∀ S ⊆ G, S.card = k → S.card + 3 ≤ (V S).card

theorem avoid_of_adm (a : Adm k G) (hk : 0 < k) : Avoid k G := by
  refine ⟨a.1,fun S s e => ?_⟩
  exact (a.2 S s (card_pos.mp (by omega)) e.le).2 e

-- Complete ambient vertex set Fin n, including isolated vertices.
noncomputable def systems (n : ℕ) (P : Fam (Fin n) → Prop) :=
  ((univ : Finset (Fin n)).powerset.powerset).filter P

noncomputable def extremum (n : ℕ) (P : Fam (Fin n) → Prop) :=
  (systems n P).sup card

theorem attains {n : ℕ} {P : Fam (Fin n) → Prop} (e : P ∅) :
    ∃ H, P H ∧ H.card = extremum n P ∧ ∀ A, P A → A.card ≤ H.card := by
  have mem : ∀ H, H ∈ systems n P ↔ P H := by
    intro H
    have all : H ⊆ (univ : Finset (Fin n)).powerset :=
      fun _ _ => mem_powerset.mpr (subset_univ _)
    simp only [systems,mem_filter,mem_powerset,all,true_and]
  obtain ⟨H,h,m⟩ := exists_max_image (systems n P) card ⟨∅,(mem _).mpr e⟩
  exact ⟨H,(mem _).mp h,le_antisymm (Finset.le_sup h) (Finset.sup_le m),fun A u => m A ((mem A).mpr u)⟩

noncomputable def density (k n : ℕ) := (extremum n (Avoid k) : ℝ) / (n : ℝ)^2
noncomputable def admDensity (k n : ℕ) := (extremum n (Adm k) : ℝ) / (n : ℝ)^2
def D (k : ℕ) := (column (k/4)).sum
noncomputable def answer (k : ℕ) : ℝ :=
  if ¬ 3 ∣ k then 3/16 else if k % 12 = 6 then 2/11
  else (2*(D k : ℝ)+1)/(12*(D k : ℝ)+4)

-- Specification only. This definition is not a proof of the target.
def Theorem11 : Prop :=
  ∀ k : ℕ, 8 ≤ k → Even k → Tendsto (density k) atTop (𝓝 (answer k))

noncomputable def pairs (G : Fam α) (r : ℕ) :=
  (V G).powersetCard 2 |>.filter (fun p => ∃ j ≤ r, Witness G p j)

lemma pair_criterion (a : Adm k G) (h : F ⊆ G) (ne : F.Nonempty) (sz : F.card ≤ k)
    (p : Finset α) :
    (V F ∪ p).card ≤ F.card + 2 ↔ Tight F ∧ p ⊆ V F := by
  constructor
  · intro l
    have lower := (a.2 F h ne sz).1
    have sub : V F ⊆ V F ∪ p := subset_union_left
    have c := card_le_card sub
    have e := eq_of_subset_of_card_le sub (by omega)
    exact ⟨⟨ne,by omega⟩,e.symm ▸ (show p ⊆ V F ∪ p from subset_union_right)⟩
  · rintro ⟨t,u⟩
    rw [union_eq_left.mpr u,t.2]

-- Section 2 interfaces. Both are discharged in PackBound / PackReduction.
def Reduction (k : ℕ) : Prop :=
  Tendsto (density k) atTop (𝓝 (limsup (admDensity k) atTop))
def Packing (k : ℕ) : Prop :=
  ∀ G : Fam ℕ, Adm k G → G.Nonempty →
    (G.card : ℝ)/(2*((pairs G (k/2)).card : ℝ)) ≤ limsup (admDensity k) atTop

theorem finiteUpper {c : ℝ} (pos : 0 < c)
    (h : ∀ n (G : Fam (Fin n)), Adm k G → c * G.card ≤ (n.choose 2 : ℝ)) :
    limsup (admDensity k) atTop ≤ 1/(2*c) := by
  apply limsup_le_of_le
  · apply isCoboundedUnder_le_of_le _ (x := (0 : ℝ))
    intro n
    exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have en : Adm k (∅ : Fam (Fin n)) := by
    refine ⟨by simp [Triple],?_⟩
    intro S s ne
    obtain ⟨e,he⟩ := ne
    exact (notMem_empty _ (s he)).elim
  obtain ⟨A,ha,e,_⟩ := attains en
  have r := h n A ha
  have b : 2*n.choose 2 ≤ n^2 := by
    rw [Nat.choose_two_right,pow_two]
    have u := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    omega
  have br : (2:ℝ)*(n.choose 2 : ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast b
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold admDensity
  rw [← e,div_le_div_iff₀ (pow_pos np 2) (by linarith : 0 < 2*c)]
  nlinarith

theorem combine {t : ℝ} (red : Reduction k)
    (lo : t ≤ limsup (admDensity k) atTop) (hi : limsup (admDensity k) atTop ≤ t) :
    Tendsto (density k) atTop (𝓝 t) := by
  rw [le_antisymm lo hi]
  exact red

theorem gain (d : ℕ) : (2*(d:ℝ)+1)/(12*(d:ℝ)+4) - 1/6 = 1/(36*(d:ℝ)+12) := by
  have x := (Nat.cast_nonneg d : (0:ℝ) ≤ d)
  have a : 12*(d:ℝ)+4 ≠ 0 := by linarith
  have b : 36*(d:ℝ)+12 ≠ 0 := by linarith
  field_simp
  ring

#print axioms attains
#print axioms pair_criterion
#print axioms finiteUpper
#print axioms combine
#print axioms gain
end BES
end
