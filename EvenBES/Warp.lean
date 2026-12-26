module
public import Seeds
@[expose] public section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

section
variable {α γ : Type} [DecidableEq α] [DecidableEq γ]
  {f : α → γ} {S T : Fam α} {X : Finset α}

def warp (f : α → γ) (S : Fam α) := S.image (Finset.image f)

lemma warpV (f : α → γ) (S : Fam α) : V (warp f S) = (V S).image f := by
  ext x
  simp only [warp,V,mem_biUnion,mem_image,id_eq]
  constructor
  · rintro ⟨_,⟨e,m,rfl⟩,a⟩
    obtain ⟨y,u,rfl⟩ := mem_image.mp a
    exact ⟨y,⟨e,m,u⟩,rfl⟩
  rintro ⟨y,⟨e,m,u⟩,rfl⟩
  exact ⟨_,⟨e,m,rfl⟩,mem_image.mpr ⟨y,u,rfl⟩⟩

omit [DecidableEq α] in
lemma innerInj (h : Set.InjOn f X) {U W : Finset α} (u : U ⊆ X) (w : W ⊆ X)
    (e : U.image f = W.image f) : U = W :=
  Subset.antisymm ((image_subset_image_iff_of_injOn h u w).mp e.le)
    ((image_subset_image_iff_of_injOn h w u).mp e.ge)

lemma warpCard (h : Set.InjOn f (V S)) : (warp f S).card = S.card :=
  card_image_of_injOn (fun _ a _ b => innerInj h (Block.edgeV a) (Block.edgeV b))

omit [DecidableEq α] in
lemma warpPowerset (h : Set.InjOn f X) (m : ℕ) :
    (X.image f).powersetCard m = warp f (X.powersetCard m) := by
  ext e
  constructor
  · intro he
    obtain ⟨s,c⟩ := mem_powersetCard.mp he
    obtain ⟨t,u,rfl⟩ := subset_image_iff.mp s
    rw [card_image_of_injOn (h.mono u)] at c
    exact mem_image.mpr ⟨t,mem_powersetCard.mpr ⟨u,c⟩,rfl⟩
  intro he
  obtain ⟨t,u,rfl⟩ := mem_image.mp he
  obtain ⟨s,c⟩ := mem_powersetCard.mp u
  exact mem_powersetCard.mpr ⟨image_subset_image s,(card_image_of_injOn (h.mono s)).trans c⟩

lemma warpTriple (h : Set.InjOn f (V S)) (t : Triple S) : Triple (warp f S) := by
  intro e m
  obtain ⟨a,u,rfl⟩ := mem_image.mp m
  exact (card_image_of_injOn (h.mono (Block.edgeV u))).trans (t _ u)

lemma warpTight (h : Set.InjOn f (V S)) : Tight (warp f S) ↔ Tight S := by
  rw [Tight,Tight,warpV,warpCard h,card_image_of_injOn h]
  exact and_congr_left' image_nonempty

lemma warpAdm (h : Set.InjOn f (V S)) (a : Adm k S) : Adm k (warp f S) := by
  refine ⟨warpTriple h a.1,fun W w ne l => ?_⟩
  obtain ⟨A,t,rfl⟩ := subset_image_iff.mp w
  have y := h.mono (monoV t)
  change (warp f A).card ≤ k at l
  rw [warpCard y] at l
  change (warp f A).card + 2 ≤ (V (warp f A)).card ∧
    ((warp f A).card = k → (warp f A).card+3 ≤ (V (warp f A)).card)
  rw [warpCard y,warpV,card_image_of_injOn y]
  exact a.2 _ t (image_nonempty.mp ne) l

lemma warpAvoid (h : Set.InjOn f (V S)) (a : Avoid k S) : Avoid k (warp f S) := by
  refine ⟨warpTriple h a.1,fun W w l => ?_⟩
  obtain ⟨A,t,rfl⟩ := subset_image_iff.mp w
  have y := h.mono (monoV t)
  change (warp f A).card = k at l
  rw [warpCard y] at l
  change (warp f A).card+3 ≤ (V (warp f A)).card
  rw [warpCard y,warpV,card_image_of_injOn y]
  exact a.2 _ t l
end

lemma warpValid {f : ℕ → ℕ} (h : Function.Injective f) (a : Valid k d β F P) :
    Valid k d β (warp f F) (warp f P) := by
  refine ⟨warpTriple h.injOn a.triple,image_nonempty.mpr a.ne,?_,?_,?_,?_⟩
  · intro p m
    obtain ⟨x,t,rfl⟩ := mem_image.mp m
    rw [warpV,card_image_of_injective _ h]
    exact ⟨(a.pair _ t).1,image_subset_image (a.pair _ t).2⟩
  · intro S s ne l
    obtain ⟨A,t,rfl⟩ := subset_image_iff.mp s
    change (warp f A).card ≤ k at l
    rw [warpCard h.injOn] at l
    change (warp f A).card + 2 ≤ (V (warp f A)).card
    rw [warpCard h.injOn,warpV,card_image_of_injective _ h]
    exact a.sparse _ t (image_nonempty.mp ne) l
  · intro S s tr l u
    obtain ⟨A,t,rfl⟩ := subset_image_iff.mp s
    have e : (A.image (Finset.image f)).card = A.card := warpCard h.injOn
    rw [e] at l u ⊢
    exact a.divides _ t ((warpTight h.injOn).mp tr) l u
  · intro S s tr l u
    obtain ⟨A,t,rfl⟩ := subset_image_iff.mp s
    have e : (A.image (Finset.image f)).card = A.card := warpCard h.injOn
    rw [e] at l u
    change (V (warp f A)).powersetCard 2 ⊆ warp f P
    rw [warpV,warpPowerset h.injOn]
    exact image_subset_image (a.paid _ t ((warpTight h.injOn).mp tr) l u)

lemma warpDebt {f : ℕ → ℕ} (h : Function.Injective f) (F P : System) :
    ((V (warp f F)).powersetCard 2 \ warp f P).card = ((V F).powersetCard 2 \ P).card := by
  rw [warpV,warpPowerset h.injOn,warp,warp,← image_sdiff _ _ (image_injective h),
    card_image_of_injective _ (image_injective h)]

end
end BES.Construct
end
