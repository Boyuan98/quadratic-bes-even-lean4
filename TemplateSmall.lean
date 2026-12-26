module
public import TemplateRatios
public import TemplateDiamond
public import TemplateArithmetic
public import PaperSmall
public import RevisionLift
@[expose] public section
/-! The other integers. Chao, Huang and Liu's value for odd k,
    specialized to triples, follows from the same sampling proof
    with a different starting configuration. -/
namespace BES.Templates
open Finset Filter Topology Construct Seeds Revision
open scoped Classical
noncomputable section
variable {k e p a b : ℕ}

theorem oddValue (hk : 3 ≤ k) (odd : ¬ 2 ∣ k) : piBES k = 1/5 := by
  apply le_antisymm (GlobalCount.densityBound (by omega : 2 ≤ k))
  by_cases t : k=3
  · subst k
    have h := paidRatio (by decide) threeSeed.1 (diamondSeed 3).ne threeSeed.2
    rw [diamondCounts.1,diamondCounts.2] at h
    norm_num at h ⊢
    exact h
  by_contra! bad
  have pos : 0 < 1/5 - piBES k := sub_pos.mpr bad
  obtain ⟨G,P,v,price,_⟩ := Sampling.liftWith (by omega : 2 ≤ k) (by decide : 1 ≤ (1:ℕ))
    (.inr ⟨le_rfl,dvd_refl 2⟩) (diamondSeed k) pos
  have w : Valid k 2 2 G P := ⟨v.triple,v.ne,v.pair,v.sparse,v.divides,
    fun S s h l c => v.paid S s h l (by omega)⟩
  have f : ratio G P / 2 ≤ piBES k :=
    lower (by omega : 4 ≤ k) odd (Construct.packing (by omega)) (Sampling.lift32 (by omega) 2) w
  rw [show ratio twoEdges fivePairs = 2/5 by
    unfold ratio;rw [diamondCounts.1,diamondCounts.2];norm_num] at price
  linarith

theorem oddStrict (hk : 5 ≤ k) (odd : ¬ 2 ∣ k) (f : feasible k e p) :
    (e:ℝ)/(2*(p:ℝ)) < piBES k := by
  have pp : (0:ℝ) < p := by exact_mod_cast (positive (by omega) f).2
  obtain ⟨F,a,n,rfl,rfl⟩ := f
  have l : 5*(F.card:ℝ) < 2*((pairs F (k/2)).card:ℝ) := by
    exact_mod_cast strictOdd a (by omega) n
  rw [oddValue (by omega) odd,div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

def optimum (k e p : ℕ) := feasible k e p ∧ (e:ℝ)/(2*(p:ℝ)) = piBES k

lemma saturate (hk : 2 ≤ k) (f : feasible k a p) (cap : p ≤ b)
    (val : piBES k = (a:ℝ)/(2*(b:ℝ))) : feasible k a b := by
  obtain ⟨x,y⟩ := positive hk f
  have v := upper hk f
  rw [val] at v
  have z : (0:ℝ) < a := by exact_mod_cast x
  have r : (0:ℝ) < p := by exact_mod_cast y
  have l : (0:ℝ) < b := by exact_mod_cast y.trans_le cap
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at v
  have t : (b:ℝ) ≤ p := by linarith [le_of_mul_le_mul_left v z]
  have u : b ≤ p := by exact_mod_cast t
  rwa [← le_antisymm cap u]

lemma smallSizes (hk : 2 ≤ k) (f : feasible k a b)
    (val : piBES k = (a:ℝ)/(2*(b:ℝ))) (co : Nat.Coprime a b) :
    optimum k e p ↔ ∃ t : ℕ, 1 ≤ t ∧ e = t*a ∧ p = t*b := by
  obtain ⟨x,y⟩ := positive hk f
  constructor
  · rintro ⟨h,z⟩
    obtain ⟨n,m⟩ := positive hk h
    rw [val,ratioIff m y] at z
    exact coprimeScale x n co z
  rintro ⟨t,ht,rfl,rfl⟩
  have z := scale f t ht
  refine ⟨z,?_⟩
  rw [val,ratioIff (positive hk z).2 y];ring

theorem sizeTwo : optimum 2 e p ↔ ∃ t : ℕ, 1 ≤ t ∧ e = t*1 ∧ p = t*3 := by
  have v : piBES 2 = ((1:ℕ):ℝ)/(2*((3:ℕ):ℝ)) := by rw [piTwo];norm_num
  refine smallSizes le_rfl ?_ v (by decide)
  have a := singleTriple (by decide : 2 ≤ 2)
  have f := onNaturals a (singleton_nonempty _)
  rw [card_singleton] at f
  apply saturate le_rfl f _ v
  have c := pcount ({{0,1,2}} : System) (2/2)
  rw [Block.singleV] at c
  exact c.trans (by decide)

theorem sizeThree : optimum 3 e p ↔ ∃ t : ℕ, 1 ≤ t ∧ e = t*2 ∧ p = t*5 := by
  have v : piBES 3 = ((2:ℕ):ℝ)/(2*((5:ℕ):ℝ)) := by
    rw [oddValue (by decide) (by decide)];norm_num
  refine smallSizes (by decide) ?_ v (by decide)
  have f := onNaturals threeSeed.1 (diamondSeed 3).ne
  rw [diamondCounts.1] at f
  exact saturate (by decide) f ((card_le_card threeSeed.2).trans diamondCounts.2.le) v

theorem sizeFour : optimum 4 e p ↔ ∃ t : ℕ, 1 ≤ t ∧ e = t*7 ∧ p = t*18 := by
  have v : piBES 4 = ((7:ℕ):ℝ)/(2*((18:ℕ):ℝ)) := by rw [piFour];norm_num
  refine smallSizes (by decide) ?_ v (by decide)
  obtain ⟨F,P,h,_,x,y,s⟩ := Tile.four
  have f := onNaturals h (card_pos.mp (by omega))
  rw [x] at f
  exact saturate (by decide) f ((card_le_card s).trans y.le) v

theorem sizeSix : optimum 6 e p ↔ ∃ t : ℕ, 1 ≤ t ∧ e = t*61 ∧ p = t*165 := by
  have v : piBES 6 = ((61:ℕ):ℝ)/(2*((165:ℕ):ℝ)) := by rw [piSix];norm_num
  refine smallSizes (by decide) ?_ v (by decide)
  obtain ⟨F,P,h,_,x,y,s⟩ := Tile.six
  have f := onNaturals h (card_pos.mp (by omega))
  rw [x] at f
  exact saturate (by decide) f ((card_le_card s).trans y.le) v

end
end BES.Templates
end
