module
public import TenBaseCost
@[expose] public section
namespace BES.Ten
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}
open BES.Tree
variable {U W₀ P₀ I₀ J₀ : Shape} {x y z : Node}
namespace Model
variable {t v : Model m L}
variable {Ξ : Finset (Model m L)}

lemma coverBase (a : Clean L) (hm : 2 ≤ m) :
    (450*factor m-150)*L.card + 150*(ones L).card + 300*(prim L).card ≤
    (∑ p ∈ allP L, fixed Ξ C E p) + (prim L).card * (150*factor m) := by
  have union : (branches L).biUnion id = L := by
    apply Subset.antisymm (biUnion_subset.mpr (fun B h => (branchMem.mp h).sub))
    intro e h
    obtain ⟨B,b,y⟩ := componentExists a.a h
    exact mem_biUnion.mpr ⟨B,branchMem.mpr b,y⟩
  have edges : L.card = ∑ B ∈ branches L, B.card := by
    have l : (branches L : Set (Fam α)).PairwiseDisjoint id := fun _ h _ t n =>
      apart a.a (branchMem.mp h) (branchMem.mp t) n
    exact (congrArg card union.symm).trans (card_biUnion l)
  have sub : ∀ D ∈ branches L, area L D ⊆ allP L := by
    intro D y
    have k := allMono (branchMem.mp y).sub
    exact union_subset ((filter_subset _ _).trans k) (sdiff_subset.trans ((filter_subset _ _).trans k))
  have u := collect (areaPW a) sub (fixed Ξ C E)
  have z := sum_le_sum (s:=branches L) fun _ m' => componentPrice (Ξ:=Ξ) (C:=C) (E:=E) a hm (branchMem.mp m')
  simp only [sum_add_distrib,← mul_sum,← edges,← sum_filter,sum_const,smul_eq_mul] at z
  change (450*factor m-150)*L.card + (ones L).card*150 + (prim L).card*300 ≤ (∑ D ∈ branches L, ∑ p ∈ area L D, fixed Ξ C E p) + 150*((prim L).card*factor m) at z
  rw [mul_left_comm (prim L).card 150]
  omega

theorem total (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) (f : Guard L C E) :
    (450*factor m-150)*L.card ≤ (∑ p ∈ allP L, cap m L C E p)*factor m := by
  obtain ⟨Ξ,c,e⟩ := makeMarket a m
  have y := coverBase (Ξ:=Ξ) (C:=C) (E:=E) a hm
  have z := payPrim a h hm c f e
  have w := sum_congr (s₁:=allP L) rfl (fun p _ => priceEq (Ξ:=Ξ) (C:=C) (E:=E) a h hm p)
  simp only [sum_add_distrib,← sum_mul] at w
  omega

lemma scale (m : ℕ) : factor m = 2*BES.D (12*m)+1 := by
  unfold factor Rec.cumulative BES.D
  rw [show 12*m/4 = 3*m by omega]

def coeff (m : ℕ) := (3:ℝ) - 1/(2*(BES.D (12*m):ℝ)+1)
lemma coeffBounds (m : ℕ) : 0 < coeff m ∧ coeff m ≤ 3 := by
  have z := (Nat.cast_nonneg (α:=ℝ) (BES.D (12*m)))
  have h : (0:ℝ) < 2*(BES.D (12*m):ℝ)+1 := by linarith
  have p := div_pos (by norm_num : (0:ℝ)<1) h
  have y : 1/(2*(BES.D (12*m):ℝ)+1) ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
  unfold coeff
  constructor <;> linarith

lemma mass (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) (f : Guard L C E) :
    Mass m L C E (coeff m) := by
  have z := total a h hm f
  have y : 150 ≤ 450*factor m := by have := fac hm;omega
  have k : (450*(factor m:ℝ)-150)*L.card ≤
      ((∑ p ∈ allP L, cap m L C E p : ℕ):ℝ)*factor m := by
    have v := Nat.cast_le (α:=ℝ) |>.mpr z
    push_cast [Nat.cast_sub y] at v
    rw [Nat.cast_sum];exact v
  have l : (0:ℝ) < factor m := by exact_mod_cast (show 0 < factor m by have := fac hm;omega)
  unfold Mass
  apply le_of_mul_le_mul_right _ l
  have r : coeff m * factor m = 3*(factor m:ℝ) - 1 := by
    have e : (factor m:ℝ) = 2*(BES.D (12*m):ℝ)+1 := by exact_mod_cast scale m
    rw [coeff,← e,sub_mul,div_mul_cancel₀ _ l.ne']
  calc
    _ = (450*(factor m:ℝ)-150)*L.card := by
      convert congrArg (fun x : ℝ => 150*x*L.card) r using 1 <;> ring
    _ ≤ _ := k

end Model
end
end BES.Ten
end
