module
public import RevisionSevenSets
@[expose] public section
/-!
Exact translation of long pairs and gaps in Section 7.
The formal criterion using two five-edge extensions of a common
three-set is equivalent to the condition d+h ≥ 3 in a rooted group.
-/
namespace BES.Revision.RowOne
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open BES.Revision.Sparse
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α}
  {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}

def under (G R D B : Fam α) := Dia G B ∧ ∃ p ∈ gaps B, p ∈ locks (R ∪ D)
def another (G R D B : Fam α) := (First G R B ∧ B ≠ D) ∨ under G R D B

def largeGroup (G R : Fam α) := 3 ≤ (kids G R First).card + (kids G R Second).card
def listed (G F : Fam α) :=
  ∃ R D B, First G R D ∧ another G R D B ∧ F = R ∪ D ∪ B ∧ largeGroup G R

lemma differentTwo (a : Clean G) (x : First G R D) (y : another G R D B) :
    Child G R B ∧ Dia G B ∧ B ≠ D := by
  rcases y with ⟨h,n⟩|⟨b,p,u,z⟩
  · exact ⟨.inl h,h.2.1,n⟩
  have k : Second G R B := ⟨b,D,x,p,u,z⟩
  exact ⟨.inr k,b,fun e => notBoth a (e.symm ▸ x) k⟩

lemma separateTwo (a : Clean G) (x : First G R D) (y : another G R D B) :
    Disjoint (R ∪ D) B := by
  obtain ⟨_,b,n⟩ := differentTwo a x y
  have ne : R ≠ B := by
    intro e
    have := x.1.2
    rw [e,b.2] at this
    contradiction
  exact disjoint_union_left.mpr ⟨apart a.a x.1.1 b.1 ne,apart a.a x.2.1.1 b.1 n.symm⟩

lemma twoMore (a : Clean G) (g : First G R D) (h : another G R D B) :
    Box G (R ∪ D ∪ B) 5 := by
  have d := separateTwo a g h
  have s := (firstBox a g).1
  rcases h with ⟨⟨_,b,p,k,u⟩,_⟩|⟨b,p,k,u⟩
  · exact (Box.add a.a s (diaBox a b) d (by decide)
      (allMono subset_union_left (show p ∈ allP R from (mem_filter.mp u).1)) (mem_sdiff.mp k).1).1
  exact (Box.add a.a s (diaBox a b) d (by decide) (lock u) (mem_sdiff.mp k).1).1

lemma onlyTwo (a : Clean G) (g : First G R D) (f : Box G F 5) (s : R ∪ D ⊆ F) :
    ∃ B, another G R D B ∧ F = R ∪ D ∪ B := by
  obtain ⟨B,eq,b,d,p,k,y⟩ := describeTwo a (firstBox a g).1 f s
  have ne : B ≠ D := by
    rintro rfl
    obtain ⟨e,u⟩ := (diaBox a b).t.1
    exact disjoint_left.mp d (mem_union_right _ u) u
  have out : p ∉ allP D := by
    intro x
    have z := (Box.add a.a (diaBox a b) (diaBox a g.2.1)
      (apart a.a b.1 g.2.1.1 ne) (by decide) (mem_sdiff.mp k).1 x).1
    exact (a.ban _ z.sub z.t).1 z.c
  refine ⟨B,?_,eq⟩
  rcases lockOrRoot a g y out with w|w
  · exact .inl ⟨⟨g.1,b,p,k,w⟩,ne⟩
  exact .inr ⟨b,p,k,w⟩

theorem filledIff (a : Clean G) (g : First G R D) (x : p ∈ locks (R ∪ D)) :
    p ∈ near G ↔ ∃ B, Dia G B ∧ p ∈ gaps B := by
  constructor
  · intro n
    have s := (firstBox a g).1
    obtain ⟨X,_,d,v,f⟩ := nearExt a s x n
    obtain ⟨B,eq,b,w,q,u,y⟩ := describeTwo a s f subset_union_left
    have sub : X ⊆ B := by
      intro e m
      have z : e ∈ R ∪ D ∪ B := eq ▸ mem_union_right _ m
      exact (mem_union.mp z).resolve_left (disjoint_left.mp d.symm m)
    have r := Box.only a.a s (diaBox a b) w (by decide) (lock x) (allMono sub v) y (mem_sdiff.mp u).1
    exact ⟨B,b,r.symm ▸ u⟩
  rintro ⟨B,b,u⟩
  exact nr.mpr (.inr ((diaBox a b).wit (mem_sdiff.mp u).1))

lemma childCard (a : Clean G) (R : Fam α) :
    (kids G R Child).card = (kids G R First).card + (kids G R Second).card := by
  have eq : kids G R Child = kids G R First ∪ kids G R Second := by
    ext
    simp only [kids,mem_filter,mem_union,Child]
    tauto
  rw [eq,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ i j => notBoth a (mem_filter.mp i).2 (mem_filter.mp j).2

lemma childMem (b : Child G R B) : B ∈ kids G R Child := by
  refine mem_filter.mpr ⟨branchMem.mpr ?_,b⟩
  exact b.elim (fun y => y.2.1.1) (fun y => y.1.1)

lemma witnessLarge (a : Clean G) (g : First G R D) (b : another G R D B)
    (x : another G R D X) (n : B ≠ X) : largeGroup G R := by
  obtain ⟨u,_,d⟩ := differentTwo a g b
  obtain ⟨v,_,e⟩ := differentTwo a g x
  have s : {B,X,D} ⊆ kids G R Child :=
    insert_subset_iff.mpr ⟨childMem u,insert_subset_iff.mpr
      ⟨childMem v,singleton_subset_iff.mpr (childMem (.inl g))⟩⟩
  have k := card_le_card s
  rw [childCard a] at k
  simpa [largeGroup,n,d,e,Ne.symm n,Ne.symm d,Ne.symm e] using k

lemma twoWays (a : Clean G) (g : First G R D) (b : another G R D B)
    (x : another G R D X) (n : B ≠ X) : chosen G (R ∪ D ∪ B) := by
  refine ⟨_,⟨R,D,g,rfl⟩,subset_union_left,_,twoMore a g x,subset_union_left,?_⟩
  intro eq
  have dis := separateTwo a g b
  obtain ⟨_,y,_⟩ := differentTwo a g b
  obtain ⟨_,z,_⟩ := differentTwo a g x
  obtain ⟨e,m⟩ := (diaBox a y).t.1
  have v : e ∈ R ∪ D ∪ X := eq ▸ mem_union_right _ m
  exact disjoint_left.mp (apart a.a y.1 z.1 n) m
    ((mem_union.mp v).resolve_left (disjoint_left.mp dis.symm m))

lemma fromList (a : Clean G) (g : First G R D) (b : another G R D B)
    (w : largeGroup G R) : chosen G (R ∪ D ∪ B) := by
  have many : 3 ≤ (kids G R Child).card := by rwa [childCard a]
  have small : ({B,D} : Finset (Fam α)).card ≤ 2 := card_le_two
  obtain ⟨X,h,n⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt small (show 2 < _ from many))
  simp only [mem_insert,mem_singleton,not_or] at n
  rcases (mem_filter.mp h).2 with z|⟨y,A,k,q,u,v⟩
  · exact twoWays a g b (.inl ⟨z,n.2⟩) (Ne.symm n.1)
  by_cases e : A = D
  · subst A
    exact twoWays a g b (.inr ⟨y,q,u,v⟩) (Ne.symm n.1)
  by_cases f : A = B
  · subst A
    have r : R ∪ D ∪ B = R ∪ B ∪ D := union_right_comm _ _ _
    rw [r]
    exact twoWays a k (.inl ⟨g,Ne.symm e⟩) (.inr ⟨y,q,u,v⟩) (Ne.symm n.2)
  exact twoWays a g b (.inl ⟨k,e⟩) (Ne.symm f)

/-- No extra five-edge patterns enter the weight calculation. -/
theorem listedIff (a : Clean G) : F ∈ usedFive G ↔ listed G F := by
  rw [fiveIff a]
  constructor
  · rintro ⟨f,S,⟨R,D,g,rfl⟩,i,J,j,y,n⟩
    obtain ⟨B,b,rfl⟩ := onlyTwo a g f i
    obtain ⟨X,x,rfl⟩ := onlyTwo a g j y
    exact ⟨R,D,B,g,b,rfl,witnessLarge a g b x (fun z => n (by rw [z]))⟩
  rintro ⟨R,D,B,g,b,rfl,w⟩
  exact ⟨twoMore a g b,fromList a g b w⟩

end
end BES.Revision.RowOne
end
