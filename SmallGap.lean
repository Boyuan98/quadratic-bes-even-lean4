module
public import SmallClosed
@[expose] public section
namespace BES.Small
open Finset Block Incidence GlobalCount
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α] {k n t i j : ℕ}
  {G B C D E A S T X Y R W : Fam α} {e f g p q z : Finset α}
  {I J : Finset (Fam α)}

lemma Host.unique3 (h : Host G D e) (a : Adm 6 G) (m : q ∈ holes (bunch D e))
    (s : T ⊆ G) (t : Tight T) (v : T.card = 3) (y : q ⊆ V T) : T = bunch D e := by
  have z := h.size a (by decide)
  have g := (h.least a (by decide) m).unique a h.sub s t y (by omega)
  exact (eq_of_subset_of_card_le g (by omega)).symm

lemma Host.uniqueGap (h : Host G D e) (a : Adm 6 G) (w : Host G E f)
    (m : q ∈ holes (bunch D e)) (n : q ∈ holes (bunch E f)) : D = E := by
  have eq := h.unique3 a m w.sub (w.shape a (by decide)).1 (w.size a (by decide)) (hole.mp n).1
  have s : E ⊆ bunch D e := eq ▸ (show E ⊆ bunch E f from subset_union_left)
  exact (h.only a (by decide) (dm.mpr ⟨s,(dm.mp w.mem).2⟩)).symm

lemma Host.outGap (h : Host G D e) (a : Adm 6 G) (m : q ∈ holes (bunch D e))
    (y : E ∈ fiber G q) : Disjoint E (bunch D e) := by
  obtain ⟨d,l⟩ := fb.mp y
  obtain ⟨s,t,c⟩ := dm.mp d
  have g := h.least a (by decide) m
  have u := h.size a (by decide)
  by_contra n
  have z := (pointPair a (by decide) y).meet a s h.sub g.tight g.inside
    ((card_union_le ..).trans (by omega)) (not_disjoint_iff_nonempty_inter.mp n)
  have v := g.least E z t (pointPair a (by decide) y).inside
  have := card_le_card v
  omega

lemma Host.noThird (h : Host G D e) (a : Adm 6 G) (m : q ∈ holes (bunch D e))
    (y : E ∈ fiber G q) : ¬ Extends G E := by
  rintro ⟨T,s,t,i,c,_⟩
  have z := (pointPair a (by decide) y).inside.trans (monoV i)
  rw [h.unique3 a m s t c z] at i
  obtain ⟨x,w⟩ := (dm.mp (fb.mp y).1).2.1.1
  exact disjoint_left.mp (h.outGap a m y) w (i w)

lemma Host.noSecond (h : Host G D e) (a : Adm 6 G) (m : q ∈ holes (bunch D e))
    (s : W ⊆ G) (u : Tight W) (c : W.card = 4) (b : bunch D e ⊆ W) :
    fiber G q = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro E y
  obtain ⟨v,t,r⟩ := dm.mp (fb.mp y).1
  have p := (hole.mp m).1.trans (monoV b)
  have d := (pointPair a (by decide) y).unique a v s u p (by omega)
  have z := card_le_card (union_subset d b)
  rw [card_union_of_disjoint (h.outGap a m y),h.size a (by decide)] at z
  omega

lemma noShadow5 (a : Adm 6 G) (s : W ⊆ G) (u : Tight W) (c : W.card = 5)
    (v : q ⊆ V W) (m : q ∈ shadow G) : q ∈ shadow W := by
  obtain ⟨r,f,t,i⟩ := sh.mp m
  by_cases b : f ∈ W
  · exact sh.mpr ⟨r,f,b,i⟩
  have d := disjoint_singleton_right.mpr b
  have y := (glue a s (singleton_subset_iff.mpr t) u (singleT (a.1 _ t)) d
    (by rw [c,card_singleton]) (r.ge.trans
      (card_le_card (subset_inter v (by rw [singleV];exact i))))).2.1
  rw [c,card_singleton] at y
  omega

lemma Host.addDiamond (h : Host G D e) (a : Adm 6 G)
    (d : E ∈ diamonds G) (o : Disjoint (bunch D e) E)
    (r : p.card = 2) (x : p ⊆ V (bunch D e)) (y : p ⊆ V E)
    (m : q ∈ holes (bunch D e)) (v : q ∈ shadow G) : q = p := by
  obtain ⟨s,t,c⟩ := dm.mp d
  have b := h.size a (by decide)
  have z := subset_inter x y
  obtain ⟨u,_,l⟩ := glue a h.sub s (h.shape a (by decide)).1 t o
    (by omega) (r.ge.trans (card_le_card z))
  obtain ⟨i,j,g⟩ := hole.mp m
  have sh := noShadow5 a (union_subset h.sub s) u
    (by rw [card_union_of_disjoint o,b,c]) (i.trans (monoV subset_union_left)) v
  rw [shadowUnion] at sh
  have f := (mem_powersetCard.mp (shadowFits _ ((mem_union.mp sh).resolve_left g))).1
  exact (eq_of_subset_of_card_le (subset_inter i f) (by omega)).trans
    (eq_of_subset_of_card_le z (by omega)).symm

end
end BES.Small
end
