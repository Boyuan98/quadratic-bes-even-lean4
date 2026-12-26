module
public import GlobalCount
@[expose] public section
namespace BES.Small
open Finset Block Incidence GlobalCount
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α] {k n t i j : ℕ}
  {G B C D E A S T X Y R W : Fam α} {e f g p q z : Finset α}
  {I J : Finset (Fam α)}

/-- The least witness is local to the given family. -/
structure Least (S : Fam α) (p : Finset α) : Prop where
  tight : Tight S
  pair : p.card = 2
  inside : p ⊆ V S
  least : ∀ R ⊆ S, Tight R → p ⊆ V R → S ⊆ R

lemma Least.meet (v : Least S p) (a : Adm k G) (s : S ⊆ G)
    (u : T ⊆ G) (t : Tight T) (y : p ⊆ V T) (l : (S ∪ T).card ≤ k)
    (m : (S ∩ T).Nonempty) : S ⊆ T := by
  obtain ⟨h,_,e,_⟩ := uncross a s u v.tight t m l
  exact (v.least _ inter_subset_left h (by rw [e];exact subset_inter v.inside y)).trans inter_subset_right

lemma Least.unique (v : Least S p) (a : Adm k G) (s : S ⊆ G)
    (u : T ⊆ G) (t : Tight T) (y : p ⊆ V T) (l : S.card+T.card = k) : S ⊆ T := by
  by_cases d : Disjoint S T
  · have c := card_le_card (subset_inter v.inside y)
    have := (glue a s u v.tight t d l.le (v.pair.ge.trans c)).2.1
    omega
  exact v.meet a s u t y ((card_union_le ..).trans l.le) (not_disjoint_iff_nonempty_inter.mp d)

def diamonds (G : Fam α) := G.powerset.filter fun D => Tight D ∧ D.card = 2
@[simp] lemma dm : D ∈ diamonds G ↔ D ⊆ G ∧ Tight D ∧ D.card = 2 := by
  simp [diamonds]
lemma dmMono (s : G ⊆ B) : diamonds G ⊆ diamonds B :=
  fun _ m => dm.mpr ⟨(dm.mp m).1.trans s,(dm.mp m).2⟩

def holes (S : Fam α) := (V S).powersetCard 2 \ shadow S
def point (D : Fam α) : Finset α := if h : (holes D).Nonempty then h.choose else ∅

lemma hole {S : Fam α} : p ∈ holes S ↔ p ⊆ V S ∧ p.card = 2 ∧ p ∉ shadow S := by
  simp [holes,and_assoc]

lemma shadowFits (D : Fam α) : shadow D ⊆ (V D).powersetCard 2 := filter_subset _ _

lemma holeSize (s : Tight S) : (holes S).card + (shadow S).card = (S.card+2).choose 2 := by
  rw [holes,card_sdiff_add_card_eq_card (shadowFits _),card_powersetCard,s.2]

lemma diamondHole (a : Adm k G) (hk : 2 ≤ k) (m : D ∈ diamonds G) :
    holes D = {point D} := by
  obtain ⟨s,t,c⟩ := dm.mp m
  have u := (branchCount a (shortBranch a s t (.inr c)) s (c.le.trans hk)).2.1
  have h := holeSize t
  rw [c,show Nat.choose (2+2) 2 = 6 by decide] at h
  have l : (holes D).card = 1 := by omega
  have v := card_pos.mp (show 0 < (holes D).card by omega)
  rw [point,dite_eq_left v]
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr v.choose_spec) (by rw [l,card_singleton])).symm

lemma pointInfo (a : Adm k G) (hk : 2 ≤ k) (m : D ∈ diamonds G) :
    Least D (point D) ∧ point D ∉ shadow D := by
  obtain ⟨s,t,c⟩ := dm.mp m
  obtain ⟨u,b,q⟩ := hole.mp (show point D ∈ holes D by rw [diamondHole a hk m];simp)
  refine ⟨⟨t,b,u,fun A x r y => ?_⟩,q⟩
  by_cases z : D ⊆ A
  · exact z
  have j := card_lt_card (show A ⊂ D from ⟨x,z⟩)
  have p := card_pos.mpr r.1
  obtain ⟨e,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
  rw [singleV] at y
  exact (q (sh.mpr ⟨b,_,singleton_subset_iff.mp x,y⟩)).elim

lemma pointDis (a : Adm k G) (hk : 4 ≤ k) (m : D ∈ diamonds G) (z : E ∈ diamonds G)
    (ne : D ≠ E) (e : point D = point E) : Disjoint D E := by
  obtain ⟨s,_,c⟩ := dm.mp m
  obtain ⟨u,t,b⟩ := dm.mp z
  have l := (pointInfo a (by omega) m).1
  have r := (pointInfo a (by omega) z).1.inside
  rw [← e] at r
  by_contra h
  have v := l.meet a s u t r ((card_union_le ..).trans (by omega))
    (not_disjoint_iff_nonempty_inter.mp h)
  exact ne (eq_of_subset_of_card_le v (by omega))

end
end BES.Small
end
