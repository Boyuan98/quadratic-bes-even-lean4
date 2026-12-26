module
public import PackLift
public import PackDense
@[expose] public section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

open Filter Topology

lemma admLe (hk : 1 ≤ k) (n : ℕ) : admDensity k n ≤ density k n := by
  have l : extremum n (Adm k) ≤ extremum n (Avoid k) := by
    apply Finset.sup_le
    intro G m
    obtain ⟨s,a⟩ := mem_filter.mp m
    exact Finset.le_sup (show G ∈ systems n (Avoid k) from
      mem_filter.mpr ⟨s,avoid_of_adm a hk⟩)
  exact div_le_div_of_nonneg_right (by exact_mod_cast l) (sq_nonneg _)

theorem packAdmissible (hk : 2 ≤ k) (a : Adm k F) (z : F.Nonempty) :
    Dense k ((F.card:ℝ)/(2*((pairs F (k/2)).card:ℝ))) := by
  have v := halfValid a z
  intro b hb
  have l : b < ratio F (pairs F (k/2))/2 := by
    unfold ratio
    rwa [← div_mul_eq_div_div,mul_comm]
  obtain ⟨G,Q,y,u,c⟩ := liftHalf hk a v (sub_pos.mpr l)
  exact packCovered hk y u b (by linarith)

theorem packAll (hk : 2 ≤ k) : PackAll k := by
  intro F a z b hb
  exact (packAdmissible hk a z b hb).mono fun n h => h.trans_le (admLe (by omega) n)

/-- Direct proof for the original unrestricted extremum (only the k-edge
    prohibition). The upper estimate comes from pruning and the lower from
    packing. Both estimates are eventual bounds at every large order. -/
theorem direct : Theorem11 := viaPacking fun _ hk _ => packAll (by omega)

#check @packAll
#print axioms packAll
#print axioms direct

end
end BES.Construct
end
