module
public import PackTransfer
@[expose] public section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

open Filter Topology

theorem limitEnvelope (hk : 2 ≤ k) (hn : 1 ≤ n) :
    density k n ≤ limitValue k + (k:ℝ)/n :=
  envelopeFrom (by omega) (limitFloor hk) (fun _ => finiteAdm hk) hn

theorem reduction (hk : 2 ≤ k) : Reduction k := by
  apply tendsto_order.mpr
  constructor
  · intro c l
    exact (denseValue hk c l).mono (fun n y => y.trans_le (admLe (by omega) n))
  exact fun _ => eventuallyFrom (fun _ => limitEnvelope hk)

theorem limitBoth (hk : 2 ≤ k) :
    Tendsto (density k) atTop (𝓝 (limitValue k)) ∧
    Tendsto (admDensity k) atTop (𝓝 (limitValue k)) := by
  refine ⟨reduction hk,tendsto_order.mpr ⟨denseValue hk,fun b l => ?_⟩⟩
  exact (eventuallyFrom (fun _ => limitEnvelope hk) l).mono
    (fun n h => (admLe (by omega) n).trans_lt h)

theorem limitEq (hk : 8 ≤ k) (ev : Even k) : limitValue k = answer k :=
  tendsto_nhds_unique (limitBoth (by omega : 2 ≤ k)).1 (direct k hk ev)

theorem mainInputs : Assembly.Inputs :=
  ⟨fun _ hk _ => reduction (by omega),fun _ hk _ => packing (by omega),
    fun _ hk _ _ => lemma32 (by omega) _,fun _ hk _ _ => lemma32 (by omega) _⟩

theorem throughAssembly : Theorem11 := Assembly.conditional mainInputs

#print axioms reduction
#print axioms packing
#print axioms limitBoth
#print axioms mainInputs
#print axioms throughAssembly

end
end BES.Construct
end
