module
public import Theorem61
@[expose] public section
/-! Additivity of the numbers of edges and paid pairs under the
    union of two admissible systems with at most one common vertex. -/
namespace BES.Templates
open Finset Block LinkCount Six
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {H G S : Fam α} {k r : ℕ}

lemma across (a : Adm k H) (b : Adm k G) (sep : (V H ∩ V G).card ≤ 1)
    (s : S ⊆ H ∪ G) (l : S.card ≤ k) :
    S ⊆ H ∨ S ⊆ G ∨ S.card + 3 ≤ (V S).card := by
  by_cases x : S ⊆ H
  · exact .inl x
  by_cases y : S ⊆ G
  · exact .inr (.inl y)
  right; right
  have i : (S ∩ H).Nonempty := by
    obtain ⟨e,q⟩ := sdiff_nonempty.mpr y
    obtain ⟨m,n⟩ := mem_sdiff.mp q
    exact ⟨e,mem_inter.mpr ⟨m,(mem_union.mp (s m)).resolve_right n⟩⟩
  have j : (S ∩ G).Nonempty := by
    obtain ⟨e,q⟩ := sdiff_nonempty.mpr x
    obtain ⟨m,n⟩ := mem_sdiff.mp q
    exact ⟨e,mem_inter.mpr ⟨m,(mem_union.mp (s m)).resolve_left n⟩⟩
  have u : (S ∩ H) ∪ (S ∩ G) = S := by rw [← inter_union_distrib_left,inter_eq_left.mpr s]
  have lo := (a.2 _ inter_subset_right i ((card_le_card inter_subset_left).trans l)).1
  have hi := (b.2 _ inter_subset_right j ((card_le_card inter_subset_left).trans l)).1
  have z := counts (S ∩ H) (S ∩ G)
  have w := card_union_le (S ∩ H) (S ∩ G)
  have c := (card_le_card (inter_subset_inter
    (monoV (show S ∩ H ⊆ H from inter_subset_right))
    (monoV (show S ∩ G ⊆ G from inter_subset_right)))).trans sep
  rw [u] at z w
  omega

lemma combine (a : Adm k H) (b : Adm k G) (sep : (V H ∩ V G).card ≤ 1) (hr : r ≤ k) :
    Adm k (H ∪ G) ∧ (H ∪ G).card = H.card + G.card ∧
    (pairs (H ∪ G) r).card = (pairs H r).card + (pairs G r).card := by
  refine ⟨⟨fun e i => (mem_union.mp i).elim (a.1 e) (b.1 e),?_⟩,?_,?_⟩
  · intro S s n l
    rcases across a b sep s l with t|t|t
    · exact a.2 _ t n l
    · exact b.2 _ t n l
    omega
  · apply card_union_of_disjoint
    exact disjoint_left.mpr fun e x y => by
      have := (card_le_card (subset_inter (edgeV x) (edgeV y))).trans sep
      have := a.1 _ x
      omega
  have eq : pairs (H ∪ G) r = pairs H r ∪ pairs G r := by
    apply Subset.antisymm _ (union_subset (monoPairs subset_union_left le_rfl)
      (monoPairs subset_union_right le_rfl))
    intro p v
    obtain ⟨j,u,c,S,s,t,z,i⟩ := memPairs.mp v
    rcases across a b sep s (by omega) with m|m|m
    · exact mem_union_left _ (memPairs.mpr ⟨j,u,c,S,m,t,z,i⟩)
    · exact mem_union_right _ (memPairs.mpr ⟨j,u,c,S,m,t,z,i⟩)
    have := t.2
    omega
  rw [eq]
  apply card_union_of_disjoint
  apply disjoint_left.mpr
  intro p x y
  obtain ⟨i,c⟩ := mem_powersetCard.mp (mem_filter.mp x).1
  have := (card_le_card (subset_inter i (mem_powersetCard.mp (mem_filter.mp y).1).1)).trans sep
  omega

end
end BES.Templates
end
