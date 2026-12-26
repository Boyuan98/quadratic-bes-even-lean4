module
public import SmallBase
@[expose] public section
namespace BES.Small
open Finset Block Incidence GlobalCount
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α] {k n t i j : ℕ}
  {G B C D E A S T X Y R W : Fam α} {e f g p q z : Finset α}
  {I J : Finset (Fam α)}

def fiber (G : Fam α) (p : Finset α) := (diamonds G).filter fun D => point D = p
@[simp] lemma fb : D ∈ fiber G p ↔ D ∈ diamonds G ∧ point D = p := mem_filter

lemma pointPair (a : Adm k G) (hk : 2 ≤ k) (m : D ∈ fiber G p) :
    Least D p := (fb.mp m).2 ▸ (pointInfo a hk (fb.mp m).1).1

lemma pairTwo (a : Adm k G) (hk : 4 ≤ k) (m : D ∈ fiber G p) (t : E ∈ fiber G p)
    (ne : D ≠ E) :
    Disjoint D E ∧ Tight (D ∪ E) ∧ (D ∪ E).card = 4 ∧ 4 < k := by
  obtain ⟨h,e⟩ := fb.mp m
  obtain ⟨y,f⟩ := fb.mp t
  have d := pointDis a hk h y ne (e.trans f.symm)
  have u := pointPair a (by omega) m
  have v := pointPair a (by omega) t
  obtain ⟨s,b,c⟩ := dm.mp h
  obtain ⟨r,i,j⟩ := dm.mp y
  have z := glue a s r b i d (by omega)
    (u.pair.ge.trans (card_le_card (subset_inter u.inside v.inside)))
  exact ⟨d,z.1,by rw [card_union_of_disjoint d,c,j],by have := z.2.1;omega⟩

lemma fiberBound (a : Adm k G) (range : k = 4 ∨ k = 6) (p : Finset α) :
    (fiber G p).card ≤ k/2-1 := by
  by_contra! b
  obtain ⟨D,m,E,y,d⟩ := one_lt_card.mp (show 1 < (fiber G p).card by omega)
  obtain ⟨_,s,v,z⟩ := pairTwo a (by omega) m y d
  have e := card_erase_add_one m
  have n := mem_erase.mpr ⟨d.symm,y⟩
  have f := card_erase_add_one n
  obtain ⟨B,t⟩ := card_pos.mp (show 0 < (((fiber G p).erase D).erase E).card by omega)
  obtain ⟨w,r⟩ := mem_erase.mp t
  obtain ⟨u,l⟩ := mem_erase.mp r
  have sub := union_subset (dm.mp (fb.mp m).1).1 (dm.mp (fb.mp y).1).1
  obtain ⟨x,g,c⟩ := dm.mp (fb.mp l).1
  have q := (pointPair a (by omega) m).inside.trans (monoV (subset_union_left (s₂:=E)))
  have h := pointPair a (by omega) l
  have dis := disjoint_union_right.mpr ⟨(pairTwo a (by omega) l m u).1,
    (pairTwo a (by omega) l y w).1⟩
  have := (glue a x sub g s dis (by omega)
    (h.pair.ge.trans (card_le_card (subset_inter h.inside q)))).2.1
  omega

def Extends (G D : Fam α) := ∃ T ⊆ G, Tight T ∧ D ⊆ T ∧ T.card = 3 ∧ point D ∉ shadow T

def Tall (G D : Fam α) := ∃ T ⊆ G, Branch T ∧ D ⊆ T ∧ T.card = 3 ∧
  ∃ W ⊆ G, Tight W ∧ T ⊆ W ∧ W.card = 4

lemma side (a : Adm 6 G) (m : D ∈ fiber G p) (t : E ∈ fiber G p) (ne : D ≠ E)
    (d : D ⊆ T) (s : T ⊆ G) (u : Tight T) (c : T.card = 3) :
    Disjoint E T := by
  obtain ⟨b,h,_⟩ := dm.mp (fb.mp t).1
  have y := (pointPair a (by decide) m).inside.trans (monoV d)
  by_contra l
  have sub := (pointPair a (by decide) t).meet a b s u y
    ((card_union_le ..).trans (by omega)) (not_disjoint_iff_nonempty_inter.mp l)
  have z := card_le_card (union_subset d sub)
  rw [(pairTwo a (by decide) m t ne).2.2.1] at z
  omega

lemma tallUnique (a : Adm 6 G) (m : D ∈ fiber G p) (v : Tall G D) (t : E ∈ fiber G p) :
    D = E := by
  obtain ⟨T,s,b,d,c,W,u,w,i,j⟩ := v
  by_contra l
  have dis := side a m t l d s (branchCount a b s (by omega)).1 c
  obtain ⟨x,g,r⟩ := dm.mp (fb.mp t).1
  have y := (pointPair a (by decide) m).inside.trans (monoV (d.trans i))
  have e := (pointPair a (by decide) t).unique a x u w y (by omega)
  have q := card_le_card (union_subset e i)
  rw [card_union_of_disjoint dis] at q
  omega

lemma extendsUnique (a : Adm 6 G) (m : D ∈ fiber G p) (v : Extends G D)
    (t : E ∈ fiber G p) (q : Extends G E) : D = E := by
  obtain ⟨T,s,tightT,d,c,no⟩ := v
  obtain ⟨W,u,tightW,h,j,_⟩ := q
  by_contra l
  have dis := side a m t l d s tightT c
  have y := (pointPair a (by decide) m).inside.trans (monoV d)
  have z := (pointPair a (by decide) t).inside.trans (monoV h)
  by_cases f : Disjoint T W
  · have p := (pointPair a (by decide) m).pair
    have := (glue a s u tightT tightW f (by omega)
      (p.ge.trans (card_le_card (subset_inter y z)))).2.1
    omega
  have ls := (card_union_le T W).trans (show T.card+W.card ≤ 6 by omega)
  obtain ⟨r,_,e,_⟩ := uncross a s u tightT tightW (not_disjoint_iff_nonempty_inter.mp f) ls
  have p' : p ⊆ V (T ∩ W) := by rw [e]; exact subset_inter y z
  have tc := card_le_card (union_subset h (inter_subset_right (s₁:=T)))
  rw [card_union_of_disjoint (dis.mono_right inter_subset_left)] at tc
  have ec := (dm.mp (fb.mp t).1).2.2
  have r' := card_pos.mpr r.1
  obtain ⟨x,eq⟩ := card_eq_one.mp (show (T ∩ W).card = 1 by omega)
  rw [eq,singleV] at p'
  rw [(fb.mp m).2] at no
  exact no (sh.mpr ⟨(pointPair a (by decide) m).pair,x,
    (mem_inter.mp (show x ∈ T ∩ W by rw [eq];simp)).1,p'⟩)

end
end BES.Small
end
