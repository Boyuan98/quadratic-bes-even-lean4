module
public import NineApps
public import Assembly
@[expose] public section
namespace BES.Nine
open Finset Block Incidence Six LinkCount External
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q : Finset α}
variable {d m i j k n : ℕ} {b u : Pack α} {I E : Finset (Pack α)}
variable {c r l : ℝ}

open Assembly Filter Topology
-- The interface from §9, discharged by the local construction of §§10–11.
def Remaining (m : ℕ) := ∀ n, LightInput (Fin n) m (rate (12*m))

theorem remaining (hm : 2 ≤ m) : Remaining m := fun _ => Ten.light hm

lemma rateBounds (k : ℕ) : 0 < rate k ∧ rate k ≤ 3 := by
  have z := (Nat.cast_nonneg (α:=ℝ) (D k))
  have h : (0:ℝ) < 2*(D k:ℝ)+1 := by linarith
  have p := div_pos (by norm_num : (0:ℝ)<1) h
  have y : 1/(2*(D k:ℝ)+1) ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
  unfold rate
  constructor <;> linarith

theorem residualOfLight (hm : 2 ≤ m) (h : Remaining m) : ResidualUpper (12*m) :=
  fun n _ a => finite94 hm (rateBounds _).1 (rateBounds _).2 (h n) a

theorem remainingBranch (hm : 2 ≤ m) (red : Reduction (12*m)) (pk : Packing (12*m))
    :
    Tendsto (density (12*m)) atTop (𝓝 (answer (12*m))) :=
  third red pk (construction _ (by omega) (by omega)) (by omega) (by omega)

theorem conditional9 (red : ∀ k, 8 ≤ k → Even k → Reduction k)
    (pk : ∀ k, 8 ≤ k → Even k → Packing k)
    (l3 : ∀ k, 8 ≤ k → Even k → ¬ 3 ∣ k → Seeds.Lift k 3)
    (l4 : ∀ k, 8 ≤ k → Even k → k % 12 = 6 → Seeds.Lift k 4)
    : Theorem11 :=
  conditional ⟨red,pk,l3,l4⟩

end
end BES.Nine
end
