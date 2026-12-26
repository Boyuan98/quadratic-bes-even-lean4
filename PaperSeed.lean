module
public import PaperPairs
@[expose] public section
namespace BES
open Finset Filter Topology Seeds Construct
open scoped Classical
noncomputable section
variable {k n m d β : ℕ}

variable {α : Type} [DecidableEq α] {X : Finset α} {E J : Fam α}

/-- The literal hypotheses on a seed in Section 3, on a finite ambient
    vertex set.  Vertices of X may be isolated and J may touch them. -/
structure PaperSeed (k d β : ℕ) (X : Finset α) (E J : Fam α) : Prop where
  edges : E ⊆ X.powersetCard 3
  ne : E.Nonempty
  shadow : Block.shadow E ⊆ J
  graph : J ⊆ X.powersetCard 2
  sparse : ∀ S ⊆ E, S.Nonempty → S.card ≤ k → S.card + 2 ≤ (V S).card
  divides : ∀ S ⊆ E, Tight S → S.card ≤ k → 3 ≤ S.card → d ∣ S.card
  paid : ∀ S ⊆ E, Tight S → S.card ≤ k → S.card ≤ β → (V S).powersetCard 2 ⊆ J

lemma PaperSeed.triple (a : PaperSeed k d β X E J) : Triple E :=
  fun _ t => (mem_powersetCard.mp (a.edges t)).2

theorem PaperSeed.adm (a : PaperSeed k d β X E J) (hk : 4 ≤ k) (nd : ¬ d ∣ k) :
    Adm k E := by
  refine ⟨a.triple,fun S s n l => ⟨a.sparse _ s n l,fun e => ?_⟩⟩
  by_contra! bad
  have := a.sparse S s n l
  exact nd (e ▸ a.divides _ s ⟨n,by omega⟩ l (by omega))

lemma paperOfValid {F P : System} (a : Valid k d β F P) (hk : 2 ≤ k) (hb : 1 ≤ β) :
    PaperSeed k d β (V F) F P := by
  refine ⟨fun e t => mem_powersetCard.mpr ⟨Block.edgeV t,a.triple _ t⟩,a.ne,?_,?_,
    a.sparse,a.divides,a.paid⟩
  · intro p u
    obtain ⟨c,e,t,s⟩ := Block.sh.mp u
    exact a.paid {e} (singleton_subset_iff.mpr t) (Block.singleT (a.triple _ t))
      (by rw [card_singleton];omega) (by rw [card_singleton];omega)
      (mem_powersetCard.mpr ⟨by rwa [Block.singleV],c⟩)
  exact fun p u => mem_powersetCard.mpr ⟨(a.pair p u).2,(a.pair p u).1⟩

/-- Discard only pairs not contained in the support and inject the support
    into the natural numbers. This cannot increase the cost. -/
lemma PaperSeed.reduce (a : PaperSeed k d β X E J) :
    ∃ F P : System, Valid k d β F P ∧ F.card = E.card ∧ P.card ≤ J.card := by
  obtain ⟨f,h⟩ := anyCoding (V E)
  let Q := J ∩ (V E).powersetCard 2
  refine ⟨warp f E,warp f Q,?_,warpCard h,card_image_le.trans (card_le_card inter_subset_left)⟩
  refine ⟨warpTriple h a.triple,image_nonempty.mpr a.ne,?_,?_,?_,?_⟩
  · intro p m
    obtain ⟨x,t,rfl⟩ := mem_image.mp m
    obtain ⟨u,c⟩ := mem_powersetCard.mp (mem_inter.mp t).2
    rw [warpV,card_image_of_injOn (h.mono u)]
    exact ⟨c,image_subset_image u⟩
  · intro S s ne l
    obtain ⟨A,t,rfl⟩ := subset_image_iff.mp s
    have y := h.mono (monoV t)
    change (warp f A).card ≤ k at l
    rw [warpCard y] at l
    change (warp f A).card + 2 ≤ (V (warp f A)).card
    rw [warpCard y,warpV,card_image_of_injOn y]
    exact a.sparse _ t (image_nonempty.mp ne) l
  · intro S s tr l u
    obtain ⟨A,t,rfl⟩ := subset_image_iff.mp s
    have y := h.mono (monoV t)
    have e : (A.image (Finset.image f)).card = A.card := warpCard y
    rw [e] at l u ⊢
    exact a.divides _ t ((warpTight y).mp tr) l u
  intro S s tr l u
  obtain ⟨A,t,rfl⟩ := subset_image_iff.mp s
  have y := h.mono (monoV t)
  have e : (A.image (Finset.image f)).card = A.card := warpCard y
  rw [e] at l u
  change (V (warp f A)).powersetCard 2 ⊆ warp f Q
  rw [warpV,warpPowerset y]
  apply image_subset_image
  intro p w
  obtain ⟨v,c⟩ := mem_powersetCard.mp w
  exact mem_inter.mpr ⟨a.paid A t ((warpTight y).mp tr) l u w,
    mem_powersetCard.mpr ⟨v.trans (monoV t),c⟩⟩

/-- Lemma 3.2 for arbitrary finite ambient sets, including isolated points.
    Neither divisibility of k nor the choice of d is needed to lift. -/
theorem lemma32Any (hk : 2 ≤ k) (hb : 2 ≤ β) (a : PaperSeed k d β X E J)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ (Y : Finset ℕ) (F P : System), PaperSeed k d (2*β+1) Y F P ∧
      (E.card:ℝ)/J.card - ε ≤ (F.card:ℝ)/P.card := by
  obtain ⟨A,B,v,e,l⟩ := a.reduce
  have p : 0 < (B.card:ℝ) := by exact_mod_cast paidPos v hk hb
  obtain ⟨F,P,u,w⟩ := lemma32 hk d β hb A B v ε ep
  refine ⟨V F,F,P,paperOfValid u hk (by omega),le_trans ?_ w⟩
  rw [ratio,e]
  exact sub_le_sub (div_le_div_of_nonneg_left
    (Nat.cast_nonneg E.card) p (by exact_mod_cast l)) le_rfl

#print axioms lemma32Any

end
end BES
end
