module
public import PaperLower
@[expose] public section
namespace BES
open Finset Filter Topology Seeds Construct
open scoped Classical
noncomputable section
variable {k n m d β : ℕ}

variable {α γ : Type} [DecidableEq α] [DecidableEq γ]
  {F J : Fam α} {p : Finset α} {f : α → γ}

omit [DecidableEq α] in
lemma anyCoding (X : Finset α) : ∃ f : α → ℕ, Set.InjOn f X := by
  classical
  refine ⟨fun x => if h : x ∈ X then (Fintype.equivFin X ⟨x,h⟩).val else 0,?_⟩
  intro x hx y hy e
  have u : x ∈ X := hx
  have v : y ∈ X := hy
  simp only [dite_eq_left u,dite_eq_left v] at e
  exact congrArg Subtype.val ((Fintype.equivFin X).injective (Fin.ext e))

lemma warpPairs (h : Set.InjOn f (V F)) (m : ℕ) :
    pairs (warp f F) m = warp f (pairs F m) := by
  ext q
  rw [LinkCount.memPairs,show warp f (pairs F m) = (pairs F m).image (Finset.image f) from rfl,mem_image]
  constructor
  · rintro ⟨j,l,c,S,s,t,e,u⟩
    obtain ⟨A,w,rfl⟩ := subset_image_iff.mp s
    have y := h.mono (monoV w)
    change q ⊆ V (warp f A) at u
    rw [warpV] at u
    obtain ⟨p,v,rfl⟩ := subset_image_iff.mp u
    rw [card_image_of_injOn (y.mono v)] at c
    refine ⟨p,LinkCount.memPairs.mpr ⟨j,l,c,A,w,(warpTight y).mp t,?_,v⟩,rfl⟩
    exact (warpCard y).symm.trans e
  rintro ⟨p,v,rfl⟩
  obtain ⟨j,l,c,A,w,t,e,u⟩ := LinkCount.memPairs.mp v
  have y := h.mono (monoV w)
  refine ⟨j,l,(card_image_of_injOn (y.mono u)).trans c,warp f A,
    image_subset_image w,(warpTight y).mpr t,(warpCard y).trans e,?_⟩
  rw [warpV]
  exact image_subset_image u

lemma pairSupport (F : Fam α) (m : ℕ) : V (pairs F m) ⊆ V F := by
  intro x t
  obtain ⟨p,v,u⟩ := mem_biUnion.mp t
  exact (mem_powersetCard.mp (mem_filter.mp v).1).1 u

lemma recodePairs (a : Adm k F) (t : F.Nonempty) (m : ℕ) :
    ∃ G : System, Adm k G ∧ G.Nonempty ∧ G.card = F.card ∧ (pairs G m).card = (pairs F m).card := by
  obtain ⟨f,h⟩ := anyCoding (V F)
  refine ⟨warp f F,warpAdm h a,image_nonempty.mpr t,warpCard h,?_⟩
  rw [warpPairs h,warpCard (h.mono (pairSupport F m))]

theorem packAdmissibleAny (hk : 2 ≤ k) (a : Adm k F) (t : F.Nonempty) :
    Dense k ((F.card:ℝ)/(2*((pairs F (k/2)).card:ℝ))) := by
  obtain ⟨G,b,u,c,e⟩ := recodePairs a t (k/2)
  rw [← c,← e]
  exact packAdmissible hk b u

theorem theorem22Any (hk : 2 ≤ k) (a : Adm k F) (t : F.Nonempty) :
    (F.card:ℝ)/(2*((pairs F (k/2)).card:ℝ)) ≤ piBES k := by
  obtain ⟨G,b,u,c,e⟩ := recodePairs a t (k/2)
  rw [← c,← e]
  exact theorem22 hk b u

/-- Equivalence with the original external pair test for r=3 and t=2. -/
theorem pairsIffConfig (a : Adm k F) (l : m ≤ k) :
    p ∈ pairs F m ↔ p.card = 2 ∧ ∃ S ⊆ F, S.Nonempty ∧ S.card ≤ m ∧
      (V S ∪ p).card ≤ S.card+2 := by
  rw [LinkCount.memPairs]
  constructor
  · rintro ⟨j,u,c,S,s,t,rfl,v⟩
    exact ⟨c,S,s,t.1,u,(pair_criterion a s t.1 (u.trans l) p).mpr ⟨t,v⟩⟩
  rintro ⟨c,S,s,n,u,w⟩
  obtain ⟨t,v⟩ := (pair_criterion a s n (u.trans l) p).mp w
  exact ⟨_,u,c,S,s,t,rfl,v⟩

/-- For the supporting graph on the same ambient vertex set, non-edge
    girth greater than k/2 means exactly that every such pair is reserved. -/
theorem girthIff (a : Adm k F) :
    pairs F (k/2) ⊆ J ↔
      ∀ S ⊆ F, S.Nonempty → S.card ≤ k/2 → (V S).card ≤ S.card+2 →
        (V S).powersetCard 2 ⊆ J := by
  constructor
  · intro u S s n l w p v
    obtain ⟨y,c⟩ := mem_powersetCard.mp v
    apply u
    exact (pairsIffConfig a (by omega)).mpr ⟨c,S,s,n,l,by rwa [union_eq_left.mpr y]⟩
  intro u p v
  obtain ⟨j,l,c,S,s,t,rfl,y⟩ := LinkCount.memPairs.mp v
  exact u S s t.1 l t.2.le (mem_powersetCard.mpr ⟨y,c⟩)

theorem supportHalf (hk : 2 ≤ k) (a : Adm k F) :
    Block.shadow F ⊆ pairs F (k/2) := by
  intro p v
  obtain ⟨c,e,w,u⟩ := Block.sh.mp v
  exact LinkCount.memPairs.mpr ⟨1,by omega,c,{e},singleton_subset_iff.mpr w,
    Block.singleT (a.1 e w),card_singleton _,by rwa [Block.singleV]⟩

/-- The r=3, t=2 supporting-graph lower bound in its liminf form.
    Even extra reserved pairs on isolated vertices are allowed. -/
theorem supportingPack (hk : 2 ≤ k) (a : Adm k F) (t : F.Nonempty)
    (g : ∀ S ⊆ F, S.Nonempty → S.card ≤ k/2 → (V S).card ≤ S.card+2 →
        (V S).powersetCard 2 ⊆ J) :
    (F.card:ℝ)/(2*(J.card:ℝ)) ≤ liminf (density k) atTop := by
  obtain ⟨G,b,u,c,e⟩ := recodePairs a t (k/2)
  have j := card_le_card ((girthIff a).mpr g)
  have p : (0:ℝ) < (pairs F (k/2)).card := by
    rw [← e]
    exact_mod_cast nonemptyPairs hk b u
  have w : ((pairs F (k/2)).card:ℝ) ≤ J.card := by exact_mod_cast j
  rw [(theorem21 hk).1.liminf_eq]
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)).trans
    (theorem22Any hk a t)

#print axioms packAdmissibleAny
#print axioms theorem22Any
#print axioms supportingPack

end
end BES
end
