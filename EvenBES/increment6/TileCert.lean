module
public import TileData
@[expose] public section
namespace BES.Tile
open Finset Block Seeds
variable {k : ℕ} {S T A B E : System} {p X e : Finset ℕ}
section

def steps4 : List Step := [⟨1,2,3,4⟩,⟨0,2,5,6⟩,⟨0,1,7,8⟩]

def steps6 : List Step := [
  ⟨1,2,3,4⟩,⟨1,2,5,6⟩,⟨0,2,7,8⟩,⟨0,2,9,10⟩,⟨0,1,11,12⟩,⟨0,1,13,14⟩,
  ⟨0,3,15,16⟩,⟨0,3,17,18⟩,⟨0,4,19,20⟩,⟨0,4,21,22⟩,
  ⟨0,5,23,24⟩,⟨0,5,25,26⟩,⟨0,6,27,28⟩,⟨0,6,29,30⟩,
  ⟨1,7,31,32⟩,⟨1,7,33,34⟩,⟨1,8,35,36⟩,⟨1,8,37,38⟩,
  ⟨1,9,39,40⟩,⟨1,9,41,42⟩,⟨1,10,43,44⟩,⟨1,10,45,46⟩,
  ⟨2,11,47,48⟩,⟨2,11,49,50⟩,⟨2,12,51,52⟩,⟨2,12,53,54⟩,
  ⟨2,13,55,56⟩,⟨2,13,57,58⟩,⟨2,14,59,60⟩,⟨2,14,61,62⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem cert4 : root.check 4 9 7 18 steps4 = true := by decide +kernel

/-! An alternative check of the small six-edge template.

Count pairs when a diamond is added. Only pairs that meet a fresh vertex
are new. Certify that all the other pairs in the new rooms were counted
earlier, using a single old room for each. This avoids reducing the final
union of all pairs to a concrete list. -/
namespace Increment
open Finset

private def rooms (t : Table) : System := (t.edges ∪ t.two) ∪ t.three
private def change (t : Table) (d : Step) : System :=
  (d.new ∪ insert d.room (d.extend t.edges)).biUnion (fun v => v.powersetCard 2)
private def freshPairs (t : Table) (d : Step) : System :=
  (change t d).filter fun p => ¬ Disjoint p d.fresh

private def audit (t : Table) (d : Step) (m : ℕ) : Bool :=
  t.ok 6 d && decide (
    (∀ X ∈ t.edges, Disjoint X d.fresh) ∧
    (∀ X ∈ t.two, Disjoint X d.fresh) ∧
    (∀ X ∈ t.three, Disjoint X d.fresh) ∧
    (∀ p ∈ change t d, Disjoint p d.fresh →
      (∃ X ∈ t.three, p ⊆ X) ∨ (∃ X ∈ t.edges, p ⊆ X)) ∧
    (freshPairs t d).card = m)

private lemma split (t : Table) (d : Step) :
    (t.add d).charge 6 = t.charge 6 ∪ change t d := by
  simp only [Table.add, Table.charge, ite_true, change, union_biUnion, biUnion_insert]
  ac_rfl

private lemma visible {t : Table} {p : Finset ℕ} :
    p ∈ t.charge 6 ↔ ∃ X ∈ rooms t, p ⊆ X ∧ p.card = 2 := by
  simp only [Table.charge, ite_true, rooms, mem_biUnion, mem_powersetCard]

private def completes (t : Table) (l : List Step) (b : ℕ) :=
  (t.charge 6).card = b → t.check 6 63 61 165 l = true

private lemma advance {t : Table} {d : Step} {l : List Step} {a b : ℕ}
    (h : audit t d a = true) (ih : completes (t.add d) l (b+a)) :
    completes t (d::l) b := by
  unfold audit at h
  rw [Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨ok, f₁, f₂, f₃, old, count⟩ := h
  have fresh : ∀ X ∈ rooms t, Disjoint X d.fresh := by
    intro X hx
    simp only [rooms, mem_union] at hx
    rcases hx with (h|h)|h
    · exact f₁ _ h
    · exact f₂ _ h
    · exact f₃ _ h
  have dj : Disjoint (t.charge 6) (freshPairs t d) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨X, hx, incl, _⟩ := visible.mp hp
    exact (mem_filter.mp hq).2 ((fresh X hx).mono_left incl)
  have eq : (t.add d).charge 6 = t.charge 6 ∪ freshPairs t d := by
    rw [split]
    ext p
    rw [mem_union, mem_union, freshPairs, mem_filter]
    refine ⟨?_, fun h => h.imp_right And.left⟩
    rintro (prev|new)
    · exact Or.inl prev
    by_cases a : Disjoint p d.fresh
    · obtain ⟨_, _, pair⟩ := mem_biUnion.mp new
      have size := (mem_powersetCard.mp pair).2
      refine Or.inl (visible.mpr ?_)
      rcases old p new a with ⟨X,hx,incl⟩|⟨X,hx,incl⟩
      · exact ⟨X, mem_union_right _ hx, incl, size⟩
      · exact ⟨X, mem_union_left _ (mem_union_left _ hx), incl, size⟩
    exact Or.inr ⟨new, a⟩
  intro n
  rw [Table.check, Bool.and_eq_true]
  refine ⟨ok, ih ?_⟩
  rw [eq, card_union_of_disjoint dj, n, count]

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000
private def t0 : Table := root
private def t1 : Table := t0.add ⟨1,2,3,4⟩
private def t2 : Table := t1.add ⟨1,2,5,6⟩
private def t3 : Table := t2.add ⟨0,2,7,8⟩
private def t4 : Table := t3.add ⟨0,2,9,10⟩
private def t5 : Table := t4.add ⟨0,1,11,12⟩
private def t6 : Table := t5.add ⟨0,1,13,14⟩
private def t7 : Table := t6.add ⟨0,3,15,16⟩
private def t8 : Table := t7.add ⟨0,3,17,18⟩
private def t9 : Table := t8.add ⟨0,4,19,20⟩
private def t10 : Table := t9.add ⟨0,4,21,22⟩
private def t11 : Table := t10.add ⟨0,5,23,24⟩
private def t12 : Table := t11.add ⟨0,5,25,26⟩
private def t13 : Table := t12.add ⟨0,6,27,28⟩
private def t14 : Table := t13.add ⟨0,6,29,30⟩
private def t15 : Table := t14.add ⟨1,7,31,32⟩
private def t16 : Table := t15.add ⟨1,7,33,34⟩
private def t17 : Table := t16.add ⟨1,8,35,36⟩
private def t18 : Table := t17.add ⟨1,8,37,38⟩
private def t19 : Table := t18.add ⟨1,9,39,40⟩
private def t20 : Table := t19.add ⟨1,9,41,42⟩
private def t21 : Table := t20.add ⟨1,10,43,44⟩
private def t22 : Table := t21.add ⟨1,10,45,46⟩
private def t23 : Table := t22.add ⟨2,11,47,48⟩
private def t24 : Table := t23.add ⟨2,11,49,50⟩
private def t25 : Table := t24.add ⟨2,12,51,52⟩
private def t26 : Table := t25.add ⟨2,12,53,54⟩
private def t27 : Table := t26.add ⟨2,13,55,56⟩
private def t28 : Table := t27.add ⟨2,13,57,58⟩
private def t29 : Table := t28.add ⟨2,14,59,60⟩
private def t30 : Table := t29.add ⟨2,14,61,62⟩

private lemma event0 : audit t0 ⟨1,2,3,4⟩ 7 = true := by decide +kernel
private lemma event1 : audit t1 ⟨1,2,5,6⟩ 7 = true := by decide +kernel
private lemma event2 : audit t2 ⟨0,2,7,8⟩ 7 = true := by decide +kernel
private lemma event3 : audit t3 ⟨0,2,9,10⟩ 7 = true := by decide +kernel
private lemma event4 : audit t4 ⟨0,1,11,12⟩ 7 = true := by decide +kernel
private lemma event5 : audit t5 ⟨0,1,13,14⟩ 7 = true := by decide +kernel
private lemma event6 : audit t6 ⟨0,3,15,16⟩ 5 = true := by decide +kernel
private lemma event7 : audit t7 ⟨0,3,17,18⟩ 5 = true := by decide +kernel
private lemma event8 : audit t8 ⟨0,4,19,20⟩ 5 = true := by decide +kernel
private lemma event9 : audit t9 ⟨0,4,21,22⟩ 5 = true := by decide +kernel
private lemma event10 : audit t10 ⟨0,5,23,24⟩ 5 = true := by decide +kernel
private lemma event11 : audit t11 ⟨0,5,25,26⟩ 5 = true := by decide +kernel
private lemma event12 : audit t12 ⟨0,6,27,28⟩ 5 = true := by decide +kernel
private lemma event13 : audit t13 ⟨0,6,29,30⟩ 5 = true := by decide +kernel
private lemma event14 : audit t14 ⟨1,7,31,32⟩ 5 = true := by decide +kernel
private lemma event15 : audit t15 ⟨1,7,33,34⟩ 5 = true := by decide +kernel
private lemma event16 : audit t16 ⟨1,8,35,36⟩ 5 = true := by decide +kernel
private lemma event17 : audit t17 ⟨1,8,37,38⟩ 5 = true := by decide +kernel
private lemma event18 : audit t18 ⟨1,9,39,40⟩ 5 = true := by decide +kernel
private lemma event19 : audit t19 ⟨1,9,41,42⟩ 5 = true := by decide +kernel
private lemma event20 : audit t20 ⟨1,10,43,44⟩ 5 = true := by decide +kernel
private lemma event21 : audit t21 ⟨1,10,45,46⟩ 5 = true := by decide +kernel
private lemma event22 : audit t22 ⟨2,11,47,48⟩ 5 = true := by decide +kernel
private lemma event23 : audit t23 ⟨2,11,49,50⟩ 5 = true := by decide +kernel
private lemma event24 : audit t24 ⟨2,12,51,52⟩ 5 = true := by decide +kernel
private lemma event25 : audit t25 ⟨2,12,53,54⟩ 5 = true := by decide +kernel
private lemma event26 : audit t26 ⟨2,13,55,56⟩ 5 = true := by decide +kernel
private lemma event27 : audit t27 ⟨2,13,57,58⟩ 5 = true := by decide +kernel
private lemma event28 : audit t28 ⟨2,14,59,60⟩ 5 = true := by decide +kernel
private lemma event29 : audit t29 ⟨2,14,61,62⟩ 5 = true := by decide +kernel

private lemma points : (V t30.edges).card = 63 := by decide +kernel
private lemma edges : t30.edges.card = 61 := by decide +kernel
private lemma initial : (t0.charge 6).card = 3 := by decide +kernel

private lemma done : completes t30 [] 165 := by
  intro pairs
  rw [Table.check, decide_eq_true_iff]
  exact ⟨points, edges, pairs⟩

private lemma all : completes t0 steps6 3 := by
  refine advance event0 ?_
  refine advance event1 ?_
  refine advance event2 ?_
  refine advance event3 ?_
  refine advance event4 ?_
  refine advance event5 ?_
  refine advance event6 ?_
  refine advance event7 ?_
  refine advance event8 ?_
  refine advance event9 ?_
  refine advance event10 ?_
  refine advance event11 ?_
  refine advance event12 ?_
  refine advance event13 ?_
  refine advance event14 ?_
  refine advance event15 ?_
  refine advance event16 ?_
  refine advance event17 ?_
  refine advance event18 ?_
  refine advance event19 ?_
  refine advance event20 ?_
  refine advance event21 ?_
  refine advance event22 ?_
  refine advance event23 ?_
  refine advance event24 ?_
  refine advance event25 ?_
  refine advance event26 ?_
  refine advance event27 ?_
  refine advance event28 ?_
  refine advance event29 ?_
  exact done
end Increment

theorem cert6 : root.check 6 63 61 165 steps6 = true :=
  Increment.all Increment.initial

#print axioms cert4
#print axioms cert6

end
end BES.Tile
end
