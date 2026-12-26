module
public import PaperBuild
@[expose] public section
namespace BES.Construct
open Finset BES.Tree
open scoped Classical
noncomputable section
variable {I J B S : Shape} {p q : Node} {i j l n m k : ℕ}

/-- p is a direct parent of q if q attaches at a vertex introduced by p. -/
def parent (I : Shape) (p q : Node) :=
  p ∈ I ∧ q ∈ I ∧ ¬ Disjoint (born p) q

def ancestry (I : Shape) := Relation.ReflTransGen (parent I)
def ancestors (I : Shape) (q : Node) := I.filter fun p => ancestry I p q
def below (I : Shape) (p : Node) := I.filter fun q => ancestry I p q
def ideal (I J : Shape) : Prop := J ⊆ I ∧ ∀ p q, parent I p q → q ∈ J → p ∈ J
def tops (J : Shape) := J.filter fun p => ∀ q ∈ J, ¬ parent J p q

lemma goodIdeal (g : Good I) :
    ideal I J ↔ J ⊆ I ∧ Good J := by
  constructor
  · rintro ⟨s,h⟩
    refine ⟨s,closed g s ?_⟩
    intro x m
    obtain ⟨p,u,v⟩ := mem_biUnion.mp m
    rcases mem_union.mp (g.v (monoV s m)) with b|b
    · exact mem_union_left _ b
    obtain ⟨q,z,y⟩ := mem_biUnion.mp b
    exact bornSub (h q p ⟨z,s u,not_disjoint_iff.mpr ⟨x,y,v⟩⟩ u) y
  rintro ⟨s,h⟩
  refine ⟨s,?_⟩
  rintro p q ⟨_,_,v⟩ u
  by_contra n
  exact v (Disjoint.mono_right (h.info u).1 (kidsDis n))

lemma tops_eq (J : Shape) : tops J = leaves J := by
  ext p
  simp only [tops,leaves,mem_filter]
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,disjoint_left.mpr ?_⟩
    intro x v w
    obtain ⟨q,u,y⟩ := mem_biUnion.mp w
    exact h q u ⟨m,u,not_disjoint_iff.mpr ⟨x,v,y⟩⟩
  rintro ⟨m,h⟩
  exact ⟨m,fun q u w => w.2.2 (Disjoint.mono_right (Block.edgeV u) h)⟩

lemma ancIdeal (I : Shape) (p : Node) : ideal I (ancestors I p) := by
  refine ⟨filter_subset _ _,fun x y e z => ?_⟩
  exact mem_filter.mpr ⟨e.1,Relation.ReflTransGen.head e (mem_filter.mp z).2⟩

lemma ideal.anc (h : ideal I J) (t : ancestry I p q) : q ∈ J → p ∈ J := by
  induction t with
  | refl => exact id
  | tail _ y ih => exact fun v => ih (h.2 _ _ y v)

lemma ancestorEq (g : Good I) (b : main B) (s : B ⊆ I) :
    ancestors I (key B) = B := by
  have y := (goodIdeal g).mpr ⟨s,b.1⟩
  exact Subset.antisymm (fun _ h => y.anc (mem_filter.mp h).2 b.mem)
    (b.minimal ((goodIdeal g).mp (ancIdeal I _)).2 (mem_filter.mpr ⟨s b.mem,.refl⟩))

lemma ancestorInfo (g : Good I) (v : p ∈ I) :
    main (ancestors I p) ∧ key (ancestors I p) = p := by
  obtain ⟨B,s,b,rfl⟩ := principal g v
  rw [ancestorEq g b s]
  exact ⟨b,rfl⟩

lemma ancestry_antisymm (g : Good I) (u : p ∈ I) (v : q ∈ I)
    (x : ancestry I p q) (y : ancestry I q p) : p = q := by
  have h : ancestors I p = ancestors I q := by
    ext z
    simp only [ancestors,mem_filter]
    exact and_congr_right fun _ => ⟨fun t => Relation.ReflTransGen.trans t x,
      fun t => Relation.ReflTransGen.trans t y⟩
  exact (ancestorInfo g u).2.symm.trans ((congrArg key h).trans (ancestorInfo g v).2)

def ideals (n j l : ℕ) :=
  (full n).powerset.filter fun J => ideal (full n) J ∧ J.card = j ∧ (tops J).card = l

theorem countIdeals (h : 1 ≤ j) (r : j ≤ n) (l : ℕ) :
    (ideals n j l).card = Rec.f j l := by
  rw [← countF h,Tree.N]
  congr 1
  ext I
  simp only [ideals,mem_filter,mem_powerset,goodIdeal (fullGood n),tops_eq,state,abv,
    live,sdiff_empty,empty_subset]
  constructor
  · exact fun ⟨_,⟨_,g⟩,u,v⟩ => ⟨⟨⟨g,u⟩,trivial⟩,v⟩
  rintro ⟨⟨⟨g,u⟩,_⟩,v⟩
  have s := inFull g (u.le.trans r)
  exact ⟨s,⟨s,g⟩,u,v⟩

lemma belowEq (w : B ∈ forest n) :
    below (full n) (key B) = (descendants B n).image key := by
  obtain ⟨b,l⟩ := fstMem.mp w
  have m := inFull b.1 l b.mem
  ext q
  simp only [below,mem_filter,mem_image,descendants]
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨J,⟨a,t⟩,_,rfl⟩ := packMem.mp u
    have v := (goodIdeal (fullGood n)).mpr ⟨inFull a.1 t,a.1⟩
    exact ⟨J,⟨fstMem.mpr ⟨a,t⟩,b.minimal a.1 (v.anc h a.mem)⟩,rfl⟩
  rintro ⟨J,⟨t,s⟩,rfl⟩
  obtain ⟨a,v⟩ := fstMem.mp t
  have y := inFull a.1 v
  have e : key B ∈ ancestors (full n) (key J) := by
    rw [ancestorEq (fullGood n) a y];exact s b.mem
  exact ⟨y a.mem,(mem_filter.mp e).2⟩

theorem descendantCount (u : p ∈ full n) :
    (below (full n) p).card = (descendants (ancestors (full n) p) n).card := by
  obtain ⟨B,⟨g,l⟩,_,rfl⟩ := packMem.mp u
  rw [ancestorEq (fullGood n) g (inFull g.1 l),belowEq (fstMem.mpr ⟨g,l⟩),
    keyCount (descendants B n) (fun _ t => (fstMem.mp (mem_filter.mp t).1).1)]

theorem lemma42Nodes (u : p ∈ full n) (h : 3 ≤ (ancestors (full n) p).card) :
    let j := (ancestors (full n) p).card
    ((below (full n) p).card:ℝ) / (full n).card ≤
      max (1/(Rec.f j 1:ℝ)) ((M j:ℝ)/Rec.f (j+1) 1) ∧
    max (1/(Rec.f j 1:ℝ)) ((M j:ℝ)/Rec.f (j+1) 1) ≤
      if j = 3 then 4/31 else 29/1904 := by
  dsimp only
  rw [descendantCount u,sizeFull]
  apply lemma42 _ h
  obtain ⟨B,⟨g,l⟩,_,rfl⟩ := packMem.mp u
  rw [ancestorEq (fullGood n) g (inFull g.1 l)]
  exact fstMem.mpr ⟨g,l⟩

#print axioms ancestry_antisymm
#print axioms countIdeals
#print axioms lemma42Nodes

end
end BES.Construct
end
