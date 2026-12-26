module
public import Prune
@[expose] public section
namespace BES.Construct
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B E : Fam α} {X : Finset α} {i j k n m : ℕ}

lemma pruneStep (a : Avoid k G) (bad : ¬ Adm k G) :
    ∃ B ⊂ G, (V B).card+3 ≤ (V G).card ∧ G.card ≤ B.card + k + ((V G).card-3) := by
  let P := fun S : Fam α => S.Nonempty ∧ S.card ≤ k ∧ (V S).card ≤ S.card+1
  have n : (G.powerset.filter P).Nonempty := by
    by_contra z
    apply bad
    refine ⟨a.1,fun S s w l => ⟨?_,a.2 S s⟩⟩
    by_contra h
    exact z ⟨S,mem_filter.mpr ⟨mem_powerset.mpr s,w,l,by omega⟩⟩
  obtain ⟨S,t,mx⟩ := exists_max_image _ card n
  obtain ⟨u,ne,l,c⟩ := mem_filter.mp t
  have s := mem_powerset.mp u
  have lt : S.card < k := by
    by_contra b
    have := a.2 S s (by omega)
    omega
  have v : 3 ≤ (V S).card := by
    obtain ⟨e,h⟩ := ne
    have i : e ⊆ V S := fun _ m => mem_biUnion.mpr ⟨_,h,m⟩
    exact (a.1 e (s h)).ge.trans (card_le_card i)
  let E := (G \ S).filter fun e => ¬ Disjoint e (V S)
  let B := (G \ S) \ E
  have es : E ⊆ G \ S := filter_subset _ _
  have bs : B ⊆ G \ S := sdiff_subset
  have cross : ∀ e ∈ E, (e \ V S).card ≤ 2 := by
    intro e h
    have q := a.1 _ (mem_sdiff.mp (es h)).1
    have y := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (mem_filter.mp h).2)
    have z := card_sdiff_add_card_inter e (V S)
    omega
  have wide : ∀ T ⊆ E, T.Nonempty → T.card ≤ k-S.card →
      T.card < (out (V S) T).card ∧ ((out (V S) T).card ≤ T.card+1 → T.card < k-S.card) := by
    intro T ts tn tl
    have d : Disjoint S T := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (es (ts y))).2 x
    have y := card_union_of_disjoint d
    have w := union_subset s ((ts.trans es).trans sdiff_subset)
    have nz : (S ∪ T).Nonempty := ne.mono subset_union_left
    have q := card_pos.mpr tn
    have h := counts S T
    have z := card_sdiff_add_card_inter (V T) (V S)
    rw [inter_comm] at z
    unfold out
    constructor
    · by_contra b
      have r := mx _ (mem_filter.mpr ⟨mem_powerset.mpr w,nz,by omega,by omega⟩)
      omega
    intro r
    by_contra b
    have := a.2 _ w (by omega)
    omega
  have size := components cross wide (by omega)
  have lim := card_le_card (outMono (X:=V S) (es.trans sdiff_subset))
  unfold out at lim size
  rw [card_sdiff_of_subset (monoV s)] at lim
  have dis : V B ⊆ V G \ V S := by
    intro x h
    obtain ⟨e,m,r⟩ := mem_biUnion.mp h
    refine mem_sdiff.mpr ⟨monoV (bs.trans sdiff_subset) h,fun b => ?_⟩
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨bs m,fun d => disjoint_left.mp d r b⟩)
  have bv := card_le_card dis
  rw [card_sdiff_of_subset (monoV s)] at bv
  have vg := card_le_card (monoV s)
  have bc : B.card = (G \ S).card - E.card := card_sdiff_of_subset es
  have gc := card_sdiff_of_subset s
  have ec := card_le_card es
  have sc := card_le_card s
  have sp := card_pos.mpr ne
  exact ⟨B,⟨bs.trans sdiff_subset,fun h => by have := card_le_card h;omega⟩,by omega,by omega⟩

end
end BES.Construct
end
