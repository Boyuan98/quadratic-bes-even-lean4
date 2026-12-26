module
public import TreeStop
public import ElevenTotal
@[expose] public section
namespace BES.Ten
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}
open BES.Tree
variable {U W₀ P₀ I₀ J₀ : Shape} {x y z : Node}

def Can (L : Fam α) (p : Finset α) := ∃ D, Dia L D ∧ p ∈ gaps D
def takeD (L : Fam α) (p : Finset α) := if h : Can L p then h.choose else ∅
lemma takeSpec (h : Can L p) : Dia L (takeD L p) ∧ p ∈ gaps (takeD L p) := by
  rw [takeD,dite_eq_left h];exact h.choose_spec
lemma takeEq (a : Clean L) (d : Dia L D) (h : p ∈ gaps D) : takeD L p = D := by
  obtain ⟨e,k⟩ := takeSpec (show Can L p from ⟨D,d,h⟩)
  by_contra n
  exact disjoint_left.mp (gapPW a e d n) k h

lemma mapPair (u : x.card = 2) (v : p.card = 2) : ∃ f : ℕ → α, x.image f = p := by
  obtain ⟨i,j,n,rfl⟩ := card_eq_two.mp u
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp v
  exact ⟨fun k => if k=i then a else b,by simp [Ne.symm n]⟩

def Fits (L : Fam α) (f : ℕ → α) (x : Node) :=
  Can L (x.image f) → (Tree.room x).image f = V (takeD L (x.image f))

lemma fitAll (a : Clean L) (g : Good U) (f : ℕ → α) :
    ∃ t : ℕ → α, base.image t = base.image f ∧ seed.image t = seed.image f ∧ ∀ x ∈ U, Fits L t x := by
  induction g with
  | nil => exact ⟨f,rfl,rfl,by simp⟩
  | @step J x b y ih =>
    obtain ⟨t,e,u,w⟩ := ih
    by_cases h : Can L (x.image t)
    · obtain ⟨d,k⟩ := takeSpec h
      obtain ⟨s,c⟩ := mem_powersetCard.mp (mem_sdiff.mp k).1
      have q := diaBox a d
      have l : (V (takeD L (x.image t)) \ x.image t).card = 2 := by
        rw [card_sdiff_of_subset s,c,q.t.2,q.c]
      obtain ⟨v,r⟩ := mapPair (bornTwo x) l
      let F := fun i => if i ∈ born x then v i else t i
      have eq : ∀ z ⊆ pts J, z.image F = z.image t := by
        intro z sub
        apply image_congr
        intro i m
        exact ite_eq_right (fun o => disjoint_left.mp (kidsDis (legalInfo y).2.2) o (sub m))
      have eq' : (born x).image F = (born x).image v :=
        image_congr fun _ m => ite_eq_left m
      refine ⟨F,(eq _ subset_union_left).trans e,
        (eq _ ((by decide : seed ⊆ base).trans subset_union_left)).trans u,?_⟩
      intro z m
      rcases mem_insert.mp m with rfl|n
      · intro _
        rw [Tree.room,image_union,eq _ (legalInfo y).1,eq',r,union_sdiff_of_subset s]
      unfold Fits
      rw [eq _ (b.info n).1,eq (Tree.room z) (union_subset (b.info n).1 (bornSub n))]
      exact w _ n
    refine ⟨t,e,u,?_⟩
    intro z m
    rcases mem_insert.mp m with rfl|n
    · exact fun z => (h z).elim
    exact w _ n

structure Model (m : ℕ) (L : Fam α) where
  R : Fam α
  D : Fam α
  f : ℕ → α
  first : First L R D
  baseEq : base.image f = V R
  seedGap : seed.image f ∈ gaps D
  fit : ∀ x ∈ (forest (3*m)).biUnion id, Fits L f x

lemma rootBox (a : Clean L) (r : Root L R) : Box L R 1 :=
  ⟨r.1.sub,(compBound a r.1).2.2.1,r.2⟩
theorem modelExists (a : Clean L) (h : First L R D) (m : ℕ) :
    ∃ t : Model m L, t.D = D ∧ t.R = R := by
  obtain ⟨p,k,y⟩ := h.2.2
  obtain ⟨s,c⟩ := mem_powersetCard.mp (mem_filter.mp y).1
  have b := rootBox a h.1
  have l : (V R \ p).card = 1 := by rw [card_sdiff_of_subset s,b.t.2,b.c,c]
  obtain ⟨x,e⟩ := card_eq_one.mp l
  obtain ⟨v,r⟩ := mapPair (x:=seed) rfl c
  let f := fun i => if i=2 then x else v i
  have u : seed.image f = p := by simpa [Tree.seed,f] using r
  have z : base.image f = V R := by
    rw [show Tree.base = Tree.seed ∪ {2} by decide,image_union,u,image_singleton,
      show f 2 = x from rfl,← e,union_sdiff_of_subset s]
  obtain ⟨t,w,q,g⟩ := fitAll a (big (P:=forest (3*m)) (f:=id) fun _ i => (fstMem.mp i).1.1) f
  exact ⟨⟨R,D,t,h,w.trans z,by rwa [q,u],g⟩,rfl,rfl⟩

namespace Model
variable (t : Model m L)
def pair (x : Node) := x.image t.f
def ok (x : Node) := Can L (t.pair x)
def piece (x : Node) := takeD L (t.pair x)
def sys (I : Shape) := t.R ∪ I.biUnion t.piece
lemma seedOK : t.ok seed := ⟨_,t.first.2.1,t.seedGap⟩
lemma startD (a : Clean L) : t.piece seed = t.D := takeEq a t.first.2.1 t.seedGap
lemma spec (h : t.ok x) : Dia L (t.piece x) ∧ t.pair x ∈ gaps (t.piece x) := takeSpec h
lemma sub (h : x ∈ U) : t.piece x ⊆ t.sys U :=
  fun _ m => mem_union_right _ (mem_biUnion.mpr ⟨_,h,m⟩)
lemma mono (s : U ⊆ W₀) : t.sys U ⊆ t.sys W₀ :=
  union_subset_union Subset.rfl (biUnion_subset_biUnion_of_subset_left _ s)
lemma ins : t.sys (insert x U) = t.sys U ∪ t.piece x := by
  simp [sys,union_comm]
lemma rootDis (a : Clean L) (h : t.ok x) : Disjoint t.R (t.piece x) := by
  have y := (t.spec h).1
  exact apart a.a t.first.1.1 y.1 (fun e => by have := t.first.1.2;rw [e,y.2] at this;contradiction)
end Model

end
end BES.Ten
end
