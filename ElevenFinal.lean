module
public import TenMass
@[expose] public section
namespace BES.Ten
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}

open Model
lemma smallAdm (h : Ordinary m G) (hm : 2 ≤ m) : Adm 12 G := by
  refine ⟨h.adm.1,?_⟩
  intro T s n l
  have y := (h.adm.2 T s n (by omega)).1
  refine ⟨y,fun c => ?_⟩
  by_contra! bad
  exact h.ordinary 1 le_rfl hm T s T (Nine.one ⟨n,by omega⟩ c)

lemma restrictOrd (h : Ordinary m G) (s : L ⊆ G) : Ordinary m L :=
  ⟨restricted h.adm s,fun i j k B u => h.ordinary i j k B (u.trans s)⟩

def localWeight (m : ℕ) (L : Fam α) (C E : Finset (Fam α)) (p : Finset α) :=
  (cap m L C E p:ℝ)/150

theorem lemma101For (hm : 2 ≤ m) (h : Ordinary m L) (a : Clean L) (f : Guard L C E) :
    Weights (6*m) L (coeff m) (localWeight m L C E) := by
  have supp : ∀ p, localWeight m L C E p ≠ 0 → p ∈ pairs L (6*m) :=
    fun p y => capSupport (C:=C) (E:=E) hm (fun z => y (by simp [localWeight,z]))
  refine ⟨?_,supp,?_⟩
  · intro p
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num),(div_le_one (by norm_num : (0:ℝ)<150)).mpr ?_⟩
    exact_mod_cast (capBound (m:=m) (L:=L) (C:=C) (E:=E) (p:=p))
  have b := Model.mass a h hm f
  unfold Mass at b
  rw [sum_subset (show pairs L (6*m) ⊆ allP L from filter_subset _ _)
    (fun p _ z => by by_contra n;exact z (supp p n))]
  simp only [localWeight,div_eq_mul_inv,← sum_mul,← Nat.cast_sum]
  rw [← div_eq_mul_inv,le_div_iff₀ (by norm_num : (0:ℝ)<150)]
  linarith

theorem lemma101 (hm : 2 ≤ m) (h : Ordinary m L)
    (ban : ∀ S ⊆ L, Tight S → S.card ≠ 4 ∧ S.card ≠ 6) :
    ∃ w, Weights (6*m) L (coeff m) w := by
  have f : Guard L ∅ ∅ := by
    rintro _ _ _ _ _ _ _ ⟨⟨_,x,_⟩,_⟩
    exact notMem_empty _ x
  exact ⟨_,lemma101For hm h ⟨smallAdm h hm,ban⟩ f⟩

theorem eqNine (hm : 2 ≤ m) (a : Residual 12 m G) (f : Frame G M L C E) :
    Weights (6*m) L (coeff m) (localWeight m L C E) ∧
    ∃ w, Weights (12*m) G (coeff m) w ∧ Thin G w ∧
      (∀ p, w p ≠ 0 → p ∈ pairs G (6*m)) ∧
      (∀ p, w p = if inside C p ∨ inside E p then 1 else localWeight m L C E p) := by
  have sub := restrictOrd (weaken a) f.ll
  have b := Model.mass f.clean sub hm (guardFrame f)
  have y := restore a hm f (coeffBounds m).2 b
  refine ⟨lemma101For hm sub f.clean (guardFrame f),?_⟩
  refine ⟨fun p => (raised m L C E p : ℝ)/150,y.1,y.2.1,y.2.2,?_⟩
  intro p
  dsimp only
  unfold raised localWeight
  split <;> norm_num

theorem lemma111 (hm : 2 ≤ m) (a : Residual 12 m G) :
    ∃ w, Weights (12*m) G (coeff m) w ∧ Thin G w ∧
      ∀ p, w p ≠ 0 → p ∈ pairs G (6*m) := by
  obtain ⟨M,L,C,E,f⟩ := decompose a.small
  obtain ⟨_,w,b,t,y,_⟩ := eqNine hm a f
  exact ⟨w,b,t,y⟩

theorem light (hm : 2 ≤ m) : LightInput α m (coeff m) := by
  intro G a
  obtain ⟨w,b,t,_⟩ := lemma111 hm a
  exact ⟨w,b,t⟩

end
end BES.Ten
end
