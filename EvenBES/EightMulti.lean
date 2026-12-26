module
public import EightAtom
@[expose] public section
namespace BES.Eight
open Seven Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k : ℕ}

variable {I C E : Finset (Fam α)}

def token (L : Fam α) (C E : Finset (Fam α)) (p : Finset α) :=
  single L E p ∨ full C E p ∨ oddEnd L C E p
def dest (L A : Fam α) (E : Finset (Fam α)) (p q : Finset α) :=
  q = p ∨ (q ∉ allP A ∧ active L E p ∧ q ∈ locks (mark L p))
def pref (A L : Fam α) (p q : Finset α) := A ∪ mark L p ∪ mark L q
structure Duo (L A : Fam α) (E : Finset (Fam α)) (p q : Finset α) : Prop where
  u : p ∈ allP A
  v : active L E p
  w : q ∈ allP A
  z : active L E q
  n : p ≠ q
lemma duoTen (f : Frame G M L C E) (x : A ∈ C) (d : Duo L A E p q) : Box G (pref A L p q) 10 := by
  obtain ⟨u,⟨_,s,g⟩,w,⟨_,t,j⟩,n⟩ := d
  have a := f.al x s.sub
  have b := f.al x t.sub
  have l := apartOn f.a (f.aa x) (liftBox s f.ll) (liftBox t f.ll) a b (by decide) n u (lock g) w (lock j)
  exact (Box.add f.a (Box.add f.a (f.aa x) (liftBox s f.ll) a (by decide) u (lock g)).1
    (liftBox t f.ll) (disjoint_union_left.mpr ⟨b,l⟩) (by decide) (allMono subset_union_left w) (lock j)).1
lemma duoDest (f : Frame G M L C E) (x : A ∈ C) (d : Duo L A E p q)
    (u : r ∈ allP A) (v : token L C E r) (e : active L E r → r = p ∨ r = q) :
    ∃ y W, dest L A E r y ∧ Box G W 1 ∧ Disjoint (pref A L p q) W ∧
      y ∈ allP (pref A L p q) ∧ y ∈ allP W ∧ (y = r → Atom L E r) := by
  have b := duoTen f x d
  have a : r ∈ allP (pref A L p q) := allMono (subset_union_left.trans subset_union_left) u
  have main : Atom L E r → ∃ W, Box G W 1 ∧ Disjoint (pref A L p q) W ∧ r ∈ allP W := by
    intro h
    obtain ⟨W,t,i,l,_,j⟩ := atomBox f x u h
    have sep : ∀ z ∈ allP A, active L E z → Disjoint (mark L z) W := by
      rintro z m ⟨_,s,g⟩
      apply j _ 3 s (by decide) z m (lock g)
      by_cases n : r = z
      · subst z; exact .inr (freeShadow f.clean s g (.inl rfl))
      exact .inl n
    exact ⟨W,t,disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨l,sep _ d.u d.v⟩,sep _ d.w d.z⟩,i⟩
  by_cases h : Atom L E r
  · obtain ⟨W,t,i,j⟩ := main h
    exact ⟨r,W,.inl rfl,t,i,a,j,fun _ => h⟩
  rcases v with s|⟨_,B,y,m⟩|⟨g,z,k,n,D,y,m⟩
  · exact (h (atomSingle f s)).elim
  · have l : Disjoint (pref A L p q) B := disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨f.ab x y,(f.bl y d.v.2.1.sub).symm⟩,(f.bl y d.z.2.1.sub).symm⟩
    exact (h (.inr ⟨B,y,nearTen f.a b (f.six.block _ y).sub l a m⟩)).elim
  have o : z ∉ allP A := fun w => n (Box.only f.a (f.aa x) (liftBox g.2.1 f.ll)
    (f.al x g.2.1.sub) (by decide) u (lock g.2.2) w (lock k))
  have ne : A ≠ D := by rintro rfl;exact o (mem_powersetCard.mpr (nv m))
  have l : Disjoint (pref A L p q) D := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨f.four.pw x y ne,(f.al y d.v.2.1.sub).symm⟩,(f.al y d.z.2.1.sub).symm⟩
  have inc : mark L r ⊆ pref A L p q := by
    rcases e g with eq|eq
    · rw [eq];exact subset_union_right.trans subset_union_left
    rw [eq];exact subset_union_right
  have w := allMono inc (lock k)
  obtain ⟨W,t,j⟩ := getBox (nearTen f.a b (f.aa y).sub l w m)
  exact ⟨z,W,.inr ⟨o,g,k⟩,liftBox t (f.aa y).sub,Disjoint.mono_right t.sub l,w,j,
    fun eq => (n eq.symm).elim⟩

lemma chooseDuo (l : 2 ≤ cnt (allP A) (active L E)) (u : p ∈ allP A) (w : q ∈ allP A)
    (n : p ≠ q) : ∃ i j, Duo L A E i j ∧ (active L E p → p = i ∨ p = j) ∧
      (active L E q → q = i ∨ q = j) := by
  have aux : ∀ p, ∃ q ∈ allP A, active L E q ∧ p ≠ q := by
    intro r
    obtain ⟨s,m,y⟩ := alt l r
    exact ⟨s,(mem_filter.mp m).1,(mem_filter.mp m).2,y⟩
  by_cases v : active L E p
  · by_cases z : active L E q
    · exact ⟨p,q,⟨u,v,w,z,n⟩,fun _ => .inl rfl,fun _ => .inr rfl⟩
    obtain ⟨s,m,y,k⟩ := aux p
    exact ⟨p,s,⟨u,v,m,y,k⟩,fun _ => .inl rfl,fun h => (z h).elim⟩
  obtain ⟨s,m,y,k⟩ := aux q
  by_cases z : active L E q
  · exact ⟨q,s,⟨w,z,m,y,k⟩,fun h => (v h).elim,fun _ => .inl rfl⟩
  obtain ⟨t,r,i,j⟩ := aux s
  exact ⟨s,t,⟨m,y,r,i,j⟩,fun h => (v h).elim,fun h => (z h).elim⟩

lemma multiToken (f : Frame G M L C E) (x : A ∈ C) (l : 2 ≤ cnt (allP A) (active L E)) :
    cnt (allP A) (token L C E) ≤ 1 := by
  apply cntOne
  intro p u v q w z n
  obtain ⟨i,j,d,g,k⟩ := chooseDuo l u w n
  obtain ⟨y,S,m,s,ds,a,b,_⟩ := duoDest f x d u v g
  obtain ⟨r,T,o,t,dt,c,h,_⟩ := duoDest f x d w z k
  refine banTen f.a (duoTen f x d) s t ds dt ?_ a b c h
  rintro rfl
  rcases m with rfl|⟨nm,i1,i2⟩ <;> rcases o with eq|⟨no,j1,j2⟩
  · exact n eq
  · exact no u
  · exact nm (eq.symm ▸ w)
  have e := sameLock f.clean i1.2.1 j1.2.1 i2 (lock j2) (.inr rfl)
  exact n (Box.only f.a (f.aa x) (liftBox i1.2.1 f.ll) (f.al x i1.2.1.sub) (by decide)
    u (lock i1.2.2) w (by rw [e];exact lock j1.2.2))

lemma multiFull (f : Frame G M L C E) (x : A ∈ C) (l : 2 ≤ cnt (allP A) (active L E))
    (u : p ∈ allP A) (v : full C E p) : Atom L E p := by
  obtain ⟨q,w,n⟩ := alt l p
  obtain ⟨i,j,d,g,_⟩ := chooseDuo l u (mem_filter.mp w).1 n
  obtain ⟨y,_,m,_,_,_,_,h⟩ := duoDest f x d u (.inr (.inl v)) g
  exact h (m.resolve_right fun k => k.2.1.1 v.1.1)

end
end BES.Eight
end
