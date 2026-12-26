module
public import NineApps
public import Theorem81
@[expose] public section
namespace BES.Nine
open Finset Block Incidence Six LinkCount External
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q : Finset α}
variable {d m i j k n : ℕ} {b u : Pack α} {I E : Finset (Pack α)}
variable {c r l : ℝ}

open Filter Topology
-- An unconditional test of the transfer using §8. No assumed residual
-- weight construction, packing or limit theorem is used in the finite result.
theorem light81 (hm : 1 ≤ m) : LightInput α m (92/31) := by
  intro G g
  obtain ⟨w,val,supp,low,total⟩ := Eight.precise81 g.small
  have inc : pairs G 6 ⊆ pairs G (12*m) := monoPairs Subset.rfl (by omega)
  refine ⟨w,⟨val,fun p n => inc (supp p n),?_⟩,?_⟩
  · have eq : ∑ p ∈ pairs G (12*m), w p = ∑ p ∈ allP G, w p := by
      apply sum_subset (show pairs G (12*m) ⊆ allP G from filter_subset _ _)
      intro p _ n
      by_contra h
      exact n (inc (supp p h))
    rw [eq]
    exact le_trans (by ring_nf;exact le_rfl : (92:ℝ)/31 * G.card ≤ 92*G.card/31) total
  intro p a b f h j
  exact (low p a b f h j).trans (by norm_num)

theorem multiple12 (hm : 1 ≤ m) (a : Adm (12*m) H) :
    92*H.card ≤ 31*(pairs H (12*m)).card := by
  have y := theorem91 (params94 hm (by norm_num : (0:ℝ) < 92/31) (by norm_num)) (input94 (light81 hm)) a
  exact_mod_cast (show 92*(H.card:ℝ) ≤ 31*((pairs H (12*m)).card:ℝ) by linarith)

theorem density12 (hm : 1 ≤ m) :
    limsup (admDensity (12*m)) atTop ≤ 31/184 := by
  have y := upper91 (params94 hm (by norm_num : (0:ℝ)<92/31) (by norm_num)) (input94 (light81 hm))
  exact y.trans (by norm_num)

end
end BES.Nine
end
