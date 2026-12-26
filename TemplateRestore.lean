module
public import RevisionRestore
@[expose] public section
/-! The half-size support and the one extra unit at the first member
    of a nonempty component. These apply to both restoration procedures. -/
namespace BES.Templates
open Finset Block Incidence Six LinkCount Nine External Revision Revision.Restore
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {H G : Fam α}
  {d m : ℕ} {allowSix : Bool} {l : List (Pack α)} {w : Finset α → ℝ} {c : ℝ}

lemma restoredHalf (a : Adm (d*m) H) (hk : 2 ≤ d*m) (s : Procedure allowSix d m H l) :
    restored d l ⊆ pairs H (d*m/2) := by
  intro p y
  obtain ⟨b,z,r⟩ := mem_biUnion.mp y
  have g := s.available b z
  rcases mem_union.mp r with i|j
  · have e := g.range
    have c := g.size
    have v : avail (floor2 d b) b.a (floor2 d b) := ⟨le_rfl,e.2,by omega⟩
    obtain ⟨T,u,t,h,inc⟩ := g.choices v
    obtain ⟨pin,pc⟩ := mem_powersetCard.mp (inc i)
    have := Nat.mul_le_mul_left d (show floor2 d b ≤ m by omega)
    exact memPairs.mpr ⟨T.card,by omega,pc,T,u.trans g.sub,t,rfl,pin⟩
  exact memPairs.mpr ⟨1,by omega,shWitness a.1 (shadowMono g.sub (spareShadow j))⟩

lemma strictGain (a : Adm (d*m) H) (s : Procedure allowSix d m H l) (n : l ≠ [])
    (ok : ∀ p, 0 ≤ w p ∧ w p ≤ 1) :
    estimate d w H l + 1 ≤ ∑ p ∈ restored d l, (1-w p) := by
  have ne : l.toFinset.Nonempty := by
    cases l with
    | nil => exact (n rfl).elim
    | cons b l => exact ⟨b,by simp⟩
  have z := accounting a s w ok
  have eq := (overlapBound a s.available s.apart).2 ne
  have cap : (volume l.toFinset:ℝ) + 1 ≤ (base l.toFinset).card + (l.length:ℝ) := by
    exact_mod_cast eq.trans (Nat.add_le_add_left (List.toFinset_card_le l) _)
  linarith

/-- When at least one set is removed the first saves a whole unit. -/
theorem strictRestore (a : Adm (d*m) H) (hk : 2 ≤ d*m)
    (s : Procedure allowSix d m H l) (n : l ≠ [])
    (wt : Weights (d*m) (after H l) c w)
    (halfSupp : ∀ p, w p ≠ 0 → p ∈ pairs (after H l) (d*m/2))
    (cost : c*H.card ≤ c*(after H l).card + estimate d w H l) :
    c*H.card+1 ≤ ((pairs H (d*m/2)).card:ℝ) := by
  have mass := wt.mass
  rw [← sum_subset (monoPairs Subset.rfl (show d*m/2 ≤ d*m by omega))
    (fun p _ z => by by_contra b;exact z (halfSupp p b))] at mass
  have t := mass.trans (sum_le_sum_of_subset_of_nonneg
    (monoPairs (afterSub H l) le_rfl) (fun p _ _ => (wt.val p).1))
  have b := (strictGain a s n wt.val).trans (sum_le_sum_of_subset_of_nonneg
    (restoredHalf a hk s) (fun p _ _ => sub_nonneg.mpr (wt.val p).2))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at b
  linarith only [b,t,cost]

end
end BES.Templates
end
