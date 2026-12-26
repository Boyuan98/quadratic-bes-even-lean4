module
public import Repeat
@[expose] public section

/-! For the graph on copies joined by a repeated unpaid pair,
    the number of repeated pairs is the number of copies minus
    the number of connected components. Connectivity is specified
    by the usual nonempty-cut condition. -/
namespace BES.Revision.Sampling
open Finset Construct
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {I J : Finset α} {X : α → Finset ℕ}
  {B : α → Fam ℕ} {i : α} {C : Finset (Finset α)}

def Connected (B : α → Fam ℕ) (I : Finset α) : Prop :=
  I.Nonempty ∧ ∀ J ⊆ I, J.Nonempty → J ≠ I →
    ∃ i ∈ I \ J, ∃ p ∈ B i, p ∈ J.biUnion B

structure Components (B : α → Fam ℕ) (I : Finset α) (C : Finset (Finset α)) : Prop where
  cover : C.biUnion id = I
  linked : ∀ S ∈ C, Connected B S
  apart : ∀ S ∈ C, ∀ T ∈ C, S ≠ T →
    Disjoint S T ∧ Disjoint (S.biUnion B) (T.biUnion B)

lemma Components.inside (c : Components B I C) {S : Finset α} (s : S ∈ C) : S ⊆ I := by
  rw [← c.cover]
  exact fun _ m => mem_biUnion.mpr ⟨S,s,m⟩

/-- A connected prefix grows by exactly two repeated vertices
    and one repeated pair at each step. -/
lemma connectedCount (fit : Fits X B I) (thin : Thin X I) (conn : Connected B I) :
    vol X I + 2 = 2*I.card + (I.biUnion X).card ∧
    vol B I + 1 = I.card + (I.biUnion B).card := by
  let P := fun J : Finset α => J.Nonempty ∧ vol X J + 2 = 2*J.card + (J.biUnion X).card ∧
    vol B J + 1 = J.card + (J.biUnion B).card
  obtain ⟨a,t⟩ := conn.1
  have p : P {a} := by simp [P,vol,add_comm]
  obtain ⟨J,m,mx⟩ := exists_max_image (I.powerset.filter P) card
    ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr t),p⟩⟩
  obtain ⟨s,n,e,b⟩ := mem_filter.mp m
  have u := mem_powerset.mp s
  by_cases eq : J = I
  · subst J;exact ⟨e,b⟩
  obtain ⟨i,h,y,r,w⟩ := conn.2 J u n eq
  obtain ⟨hi,ni⟩ := mem_sdiff.mp h
  have z := insert_subset hi u
  have l := thin _ z (insert_nonempty _ _)
  have qc := card_insert_of_notMem ni
  have tx : vol X (insert i J) = (X i).card + vol X J := sum_insert ni
  have tb : vol B (insert i J) = (B i).card + vol B J := sum_insert ni
  rw [biUnion_insert,tx,qc] at l
  have ix := card_union_add_card_inter (X i) (J.biUnion X)
  have ib := card_union_add_card_inter (B i) (J.biUnion B)
  have ub := onePair fit u hi (by omega)
  have lb : 2 ≤ (X i ∩ J.biUnion X).card := by
    obtain ⟨j,f,g⟩ := mem_biUnion.mp w
    obtain ⟨o,c⟩ := mem_powersetCard.mp (fit i hi r)
    have q := (mem_powersetCard.mp (fit j (u f) g)).1
    exact c.ge.trans (card_le_card (subset_inter o (fun _ hy => mem_biUnion.mpr ⟨j,f,q hy⟩)))
  have lp : 0 < (B i ∩ J.biUnion B).card := card_pos.mpr ⟨y,mem_inter.mpr ⟨r,w⟩⟩
  have step : P (insert i J) := by
    refine ⟨insert_nonempty _ _,?_,?_⟩
    · rw [biUnion_insert,tx,qc];omega
    rw [biUnion_insert,tb,qc];omega
  have := mx _ (mem_filter.mpr ⟨mem_powerset.mpr z,step⟩)
  omega

lemma Components.merge {D : Finset (Finset α)} (c : Components B J C)
    (d : Components B (I \ J) D) (sub : J ⊆ I)
    (sep : Disjoint (J.biUnion B) ((I \ J).biUnion B)) :
    Disjoint C D ∧ Components B I (C ∪ D) := by
  have cross : ∀ S ∈ C, ∀ T ∈ D, Disjoint S T ∧ Disjoint (S.biUnion B) (T.biUnion B) := by
    intro S s T t
    have a := c.inside s
    have b := d.inside t
    exact ⟨Disjoint.mono a b disjoint_sdiff_self_right,
      Disjoint.mono (biUnion_subset_biUnion_of_subset_left B a)
        (biUnion_subset_biUnion_of_subset_left B b) sep⟩
  refine ⟨?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro S s t
    obtain ⟨i,m⟩ := (c.linked S s).1
    exact disjoint_left.mp (cross _ s _ t).1 m m
  · rw [union_biUnion,c.cover,d.cover,union_sdiff_of_subset sub]
  · intro S s
    exact (mem_union.mp s).elim (c.linked S) (d.linked S)
  intro S s T t ne
  rcases mem_union.mp s with a|a <;> rcases mem_union.mp t with b|b
  · exact c.apart _ a _ b ne
  · exact cross _ a _ b
  · exact ⟨(cross _ b _ a).1.symm,(cross _ b _ a).2.symm⟩
  exact d.apart _ a _ b ne

/-- Strictly positive order. The empty graph also satisfies the
    formula with no components, but is never used in the lifting. -/
theorem componentFormula (fit : Fits X B I) (thin : Thin X I) (ne : I.Nonempty) :
    ∃ C, Components B I C ∧ vol B I + C.card = I.card + (I.biUnion B).card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases co : Connected B I
    · refine ⟨{I},⟨by simp,?_,?_⟩,?_⟩
      · simpa
      · simp
      rw [card_singleton]
      exact (connectedCount fit thin co).2
    have cut : ∃ J ⊆ I, J.Nonempty ∧ J ≠ I ∧
        Disjoint (J.biUnion B) ((I \ J).biUnion B) := by
      by_contra! nc
      apply co
      refine ⟨ne,?_⟩
      intro J s n h
      obtain ⟨p,u,v⟩ := not_disjoint_iff.mp (nc _ s n h)
      obtain ⟨i,m,w⟩ := mem_biUnion.mp v
      exact ⟨i,m,p,w,u⟩
    obtain ⟨J,s,n,e,d⟩ := cut
    have r : (I \ J).Nonempty := sdiff_nonempty.mpr (fun q => e (Subset.antisymm s q))
    have u : I \ J ⊆ I := sdiff_subset
    have j := card_sdiff_of_subset s
    have nj := card_pos.mpr n
    have cc := card_le_card s
    obtain ⟨C,c,l⟩ := ih J ⟨s,fun q => e (Subset.antisymm s q)⟩
      (fun _ t => fit _ (s t)) (fun _ t => thin _ (t.trans s)) n
    obtain ⟨D,a,b⟩ := ih (I \ J) ⟨u,fun q => by have := card_le_card q;omega⟩
      (fun _ t => fit _ (u t)) (fun _ t => thin _ (t.trans u)) r
    obtain ⟨h,f⟩ := c.merge a s d
    refine ⟨C ∪ D,f,?_⟩
    have v : vol B (I \ J) + vol B J = vol B I := sum_sdiff s
    have g := card_union_of_disjoint d
    rw [← union_biUnion,union_sdiff_of_subset s] at g
    rw [card_union_of_disjoint h]
    omega

theorem connectedOfMany (fit : Fits X B I) (thin : Thin X I) (ne : I.Nonempty)
    (many : I.card + (I.biUnion B).card ≤ vol B I + 1) :
    Connected B I := by
  obtain ⟨C,c,e⟩ := componentFormula fit thin ne
  have n : C.Nonempty := by
    obtain ⟨i,mi⟩ := ne
    rw [← c.cover] at mi
    obtain ⟨J,s,_⟩ := mem_biUnion.mp mi
    exact ⟨_,s⟩
  obtain ⟨J,h⟩ := card_eq_one.mp (show C.card = 1 by have := card_pos.mpr n; omega)
  have v := c.cover
  rw [h,singleton_biUnion,id_eq] at v
  rw [← v]
  exact c.linked _ (by rw [h]; exact mem_singleton_self _)

lemma eachShares (fit : Fits X B I) (thin : Thin X I) (two : 2 ≤ I.card)
    (many : I.card + (I.biUnion B).card ≤ vol B I + 1) (h : i ∈ I) :
    ∃ p ∈ B i, p ∈ (I.erase i).biUnion B := by
  have conn := connectedOfMany fit thin ⟨_,h⟩ many
  have pos := card_erase_add_one h
  have small : I.erase i ≠ I := by intro e; have := congrArg card e; omega
  obtain ⟨j,g,p,v,w⟩ := conn.2 (I.erase i) (erase_subset _ _) (card_pos.mp (by omega)) small
  have eq : j = i := by
    obtain ⟨x,y⟩ := mem_sdiff.mp g
    exact by_contra fun z => y (mem_erase.mpr ⟨z,x⟩)
  subst j
  exact ⟨p,v,w⟩

end
end BES.Revision.Sampling
end
