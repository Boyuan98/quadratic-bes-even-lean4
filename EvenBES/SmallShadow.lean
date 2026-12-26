module
public import SmallGap
@[expose] public section
namespace BES.Small
open Finset Block Incidence GlobalCount
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α] {k n t i j : ℕ}
  {G B C D E A S T X Y R W : Fam α} {e f g p q z : Finset α}
  {I J : Finset (Fam α)}

lemma noShadow4 (a : Adm 6 G) (s : W ⊆ G) (u : Tight W) (c : W.card = 4)
    (m : p ∈ holes W) (n : q ∈ holes W) (i : p ∈ shadow G) (j : q ∈ shadow G) :
    p = q := by
  obtain ⟨v,r,b⟩ := hole.mp m
  obtain ⟨w,l,d⟩ := hole.mp n
  obtain ⟨_,f,t,y⟩ := sh.mp i
  have z : f ∉ W := fun h => b (sh.mpr ⟨r,f,h,y⟩)
  have g := disjoint_singleton_right.mpr z
  have yf : p ⊆ V {f} := by rwa [singleV]
  obtain ⟨x,_,e⟩ := glue a s (singleton_subset_iff.mpr t) u (singleT (a.1 _ t)) g
    (by rw [card_singleton];omega) (r.ge.trans (card_le_card (subset_inter v yf)))
  have h := noShadow5 a (union_subset s (singleton_subset_iff.mpr t)) x
    (by rw [card_union_of_disjoint g,c,card_singleton]) (w.trans (monoV subset_union_left)) j
  rw [shadowUnion] at h
  have fsub := (mem_powersetCard.mp (shadowFits _ ((mem_union.mp h).resolve_left d))).1
  exact (eq_of_subset_of_card_le (subset_inter v yf) (by omega)).trans
    (eq_of_subset_of_card_le (subset_inter w fsub) (by omega)).symm

def OpenGap (G T : Fam α) :=
  ∃ q ∈ holes T, q ∉ shadow G ∧ ∃ W ⊆ G, Tight W ∧ W.card = 4 ∧ T ⊆ W

lemma Host.openHard (h : Host G D e) (a : Adm 6 G) (c : ¬ Closed G (bunch D e)) :
    OpenGap G (bunch D e) := by
  obtain ⟨_,W,s,u,b,t,y⟩ := h.four a (by decide) c
  have l : holes (bunch D e) ⊆ holes W := by
    intro q m
    obtain ⟨v,z,_⟩ := hole.mp m
    exact hole.mpr ⟨v.trans (monoV t),z,fun i => disjoint_left.mp y i m⟩
  by_contra no
  have sh : ∀ q ∈ holes (bunch D e), q ∈ shadow G := by
    intro q m
    by_contra o
    exact no ⟨q,m,o,W,s,u,b,t⟩
  obtain ⟨p,i,q,j,n⟩ := one_lt_card.mp (show 1 < (holes (bunch D e)).card by
    rw [h.gapCount a (by decide)];decide)
  exact n (noShadow4 a s u b (l i) (l j) (sh p i) (sh q j))

lemma Host.openBright (h : Host G D e) (a : Adm 6 G) (c : Closed G (bunch D e))
    (m : p ∈ holes (bunch D e)) (b : Bright G p) : OpenGap G (bunch D e) := by
  obtain ⟨f,i,y,A,s,t,g,v⟩ := b
  obtain ⟨u,z,o⟩ := hole.mp m
  have outside : f ∉ bunch D e := fun r => o (sh.mpr ⟨z,f,r,y⟩)
  have v' := y.trans (edgeV g)
  rcases v with v|v
  · have d := dm.mpr ⟨s,t,v⟩
    have dis : Disjoint (bunch D e) A := by
      by_contra no
      have eq := h.isolated a (by decide) c d (not_disjoint_iff_nonempty_inter.mp no)
      exact outside (mem_union_left _ (eq ▸ g))
    have l := h.size a (by decide)
    have y' : p ⊆ V {f} := by rwa [singleV]
    obtain ⟨r,_,_⟩ := glue a h.sub (singleton_subset_iff.mpr i) (h.shape a (by decide)).1
      (singleT (a.1 _ i)) (disjoint_singleton_right.mpr outside)
      (by rw [card_singleton];omega) (z.ge.trans (card_le_card (subset_inter u y')))
    obtain ⟨q,j,n⟩ := exists_mem_notMem_of_card_lt_card
      (show ({p} : Fam α).card < (holes (bunch D e)).card by
        rw [card_singleton,h.gapCount a (by decide)];decide)
    refine ⟨q,j,fun m => n (mem_singleton.mpr (h.addDiamond a d dis z u v' j m)),_,
      union_subset h.sub (singleton_subset_iff.mpr i),r,?_,subset_union_left⟩
    rw [card_union_of_disjoint (disjoint_singleton_right.mpr outside),l,card_singleton]
  exact (outside (h.unique3 a m s t v v' ▸ g)).elim

lemma Host.second (h : Host G D e) (a : Adm 6 G) (c : Closed G (bunch D e))
    (v : Host G E e) (ne : D ≠ E) (m : q ∈ holes (bunch D e)) :
    q ∉ shadow G := by
  have dis : Disjoint (bunch D e) E := by
    by_contra no
    exact ne (h.isolated a (by decide) c v.mem (not_disjoint_iff_nonempty_inter.mp no)).symm
  have r := (pointInfo a (by decide) v.mem).1
  have y := v.covers.trans (edgeV (show e ∈ bunch D e from mem_union_right _ (mem_singleton_self _)))
  intro t
  have eq := h.addDiamond a v.mem dis r.pair y r.inside m t
  exact (hole.mp m).2.2 (sh.mpr ⟨(hole.mp m).2.1,e,mem_union_right _ (mem_singleton_self _),
    by rw [eq];exact v.covers⟩)

end
end BES.Small
end
