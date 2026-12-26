module
public import SevenSum
@[expose] public section
namespace BES.Seven
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k : ℕ}

-- Explicit rooted groups of §7.1, independent of the sum over incidences.
def Root (G R : Fam α) := Component G R ∧ R.card = 1
def Dia (G D : Fam α) := Component G D ∧ D.card = 2
def First (G R D : Fam α) := Root G R ∧ Dia G D ∧ ∃ p ∈ gaps D, p ∈ shadow R
def Second (G R X : Fam α) := Dia G X ∧ ∃ D, First G R D ∧ ∃ p ∈ gaps X, p ∈ locks (R ∪ D)
def Child (G R D : Fam α) := First G R D ∨ Second G R D
def kids (G R : Fam α) (h : Fam α → Fam α → Fam α → Prop) :=
  (branches G).filter (h G R)
lemma diaBox (a : Clean G) (h : Dia G D) : Box G D 2 := ⟨h.1.sub,(compBound a h.1).2.2.1,h.2⟩
lemma gapOne (a : Clean G) (h : Dia G D) : (gaps D).card = 1 := by
  have n : (allP D).card = 6 := (diaBox a h).count
  have m := (compBound a h.1).2.2.2.1
  change (allP D \ shadow D).card = 1
  rw [card_sdiff_of_subset (show shadow D ⊆ allP D from filter_subset _ _),n,m,h.2]
lemma gapPW (a : Clean G) (h : Dia G D) (g : Dia G X) (n : D ≠ X) :
    Disjoint (gaps D) (gaps X) := by
  apply disjoint_left.mpr
  intro p m l
  have f := (Box.add a.a (diaBox a h) (diaBox a g) (apart a.a h.1 g.1 n) (by decide)
    (mem_sdiff.mp m).1 (mem_sdiff.mp l).1).1
  exact (a.ban _ f.sub f.t).1 f.c
lemma firstBox (a : Clean G) (h : First G R D) :
    Box G (R ∪ D) 3 ∧ (locks (R ∪ D)).card = 2 := by
  obtain ⟨b,d,p,m,y⟩ := h
  have i := (mem_sdiff.mp m).1
  have g := diaBox a d
  have u : p ∈ near D := nr.mpr (.inr ((show Box D D 2 from ⟨Subset.rfl,g.t,g.c⟩).wit i))
  obtain ⟨S,c,z,k,l⟩ := coverRoot a d.1 d.2 u (mem_sdiff.mp m).2 (shadowMono b.1.sub y)
  have eq : R = S := by
    by_contra n
    have s := triBox (mem_filter.mp k).1
    have r : Box G R 1 := ⟨b.1.sub,(compBound a b.1).2.2.1,b.2⟩
    have nd : R ≠ D := fun e => by have := b.2;have := d.2;subst D;omega
    have t := (Box.add a.a r s (disjoint_union_right.mpr ⟨apart a.a b.1 c n,apart a.a b.1 d.1 nd⟩)
      (by decide) (show p ∈ allP R from (mem_filter.mp y).1) (allMono subset_union_right i)).1
    exact (a.ban _ t.sub t.t).1 t.c
  subst S
  exact ⟨triBox (mem_filter.mp k).1,l⟩

lemma gapSame (a : Clean G) (h : Dia G D) (u : p ∈ gaps D) (v : q ∈ gaps D) : p = q :=
  card_le_one.mp (gapOne a h).le p u q v
lemma notBoth (a : Clean G) (h : First G R X) (g : Second G S X) : False := by
  obtain ⟨r,x,p,m,v⟩ := h
  obtain ⟨_,D,k,q,u,w⟩ := g
  have := gapSame a x m u
  subst q
  exact freeShadow a (firstBox a k).1 w (.inl rfl) (shadowMono r.1.sub v)
lemma sameRoot (a : Clean G) (h : Child G R X) (g : Child G S X) : R = S := by
  rcases h with h|h <;> rcases g with g|g
  · obtain ⟨r,x,p,m,v⟩ := h
    obtain ⟨s,_,q,u,w⟩ := g
    have := gapSame a x m u
    subst q
    exact unique r.1 s.1 v w
  · exact (notBoth a h g).elim
  · exact (notBoth a g h).elim
  obtain ⟨x,D,k,p,m,v⟩ := h
  obtain ⟨_,Y,l,q,u,w⟩ := g
  have := gapSame a x m u
  subst q
  have eq := sameLock a (firstBox a k).1 (firstBox a l).1 v (lock w) (.inr rfl)
  by_contra n
  have ne : R ≠ Y := by
    intro e
    have := k.1.2
    have := l.2.1.2
    subst Y
    omega
  have d := disjoint_union_right.mpr ⟨apart a.a k.1.1 l.1.1 n,apart a.a k.1.1 l.2.1.1 ne⟩
  obtain ⟨e,y⟩ := branchNE k.1.1.conn
  exact disjoint_left.mp d y (eq ▸ mem_union_left D y)

def leader (G X : Fam α) := if h : ∃ R, Child G R X then h.choose else X
lemma leaderEq (a : Clean G) (h : Child G R X) : leader G X = R := by
  have v : ∃ R, Child G R X := ⟨R,h⟩
  rw [leader,dite_eq_left v]
  exact sameRoot a v.choose_spec h
def group (G R : Fam α) := (branches G).filter fun D => leader G D = R
def grouped (G R : Fam α) := (group G R).biUnion id
theorem partition (a : Clean G) :
    (branches G).biUnion (grouped G) = G ∧ (branches G : Set (Fam α)).PairwiseDisjoint (grouped G) := by
  constructor
  · apply Subset.antisymm (biUnion_subset.mpr (fun _ _ => biUnion_subset.mpr
      fun _ m => (branchMem.mp (mem_filter.mp m).1).sub))
    intro e h
    obtain ⟨X,x,y⟩ := componentExists a.a h
    have b : leader G X ∈ branches G := by
      unfold leader
      split
      next v =>
        rcases v.choose_spec with m|⟨_,D,m,_⟩ <;> exact branchMem.mpr m.1.1
      exact branchMem.mpr x
    exact mem_biUnion.mpr ⟨_,b,mem_biUnion.mpr ⟨X,mem_filter.mpr ⟨branchMem.mpr x,rfl⟩,y⟩⟩
  intro R _ S _ n
  apply disjoint_left.mpr
  intro e u v
  obtain ⟨D,m,h⟩ := mem_biUnion.mp u
  obtain ⟨X,k,g⟩ := mem_biUnion.mp v
  obtain ⟨b,y⟩ := mem_filter.mp m
  obtain ⟨c,z⟩ := mem_filter.mp k
  exact disjoint_left.mp (apart a.a (branchMem.mp b) (branchMem.mp c) (by rintro rfl;exact n (y.symm.trans z))) h g

lemma bounds (a : Clean G) (r : Root G R) :
    (kids G R First).card ≤ 3 ∧ (kids G R Second).card ≤ 2*(kids G R First).card := by
  have aux : ∀ I : Finset (Fam α), (∀ D ∈ I, Dia G D) → (I.biUnion gaps).card = I.card := by
    intro I h
    have pw : (I : Set (Fam α)).PairwiseDisjoint gaps :=
      fun _ x _ y n => gapPW a (h _ x) (h _ y) n
    rw [card_biUnion pw,sum_congr rfl (fun D x => gapOne a (h D x)),sum_const,smul_eq_mul,mul_one]
  have root : Box G R 1 := ⟨r.1.sub,(compBound a r.1).2.2.1,r.2⟩
  constructor
  · rw [← aux (kids G R First) (fun _ m => (mem_filter.mp m).2.2.1)]
    apply le_trans _ (show (allP R).card = 3 from root.count).le
    apply card_le_card
    apply biUnion_subset.mpr
    intro D h q v
    obtain ⟨_,_,d,p,m,y⟩ := mem_filter.mp h
    rw [gapSame a d v m]
    exact (mem_filter.mp y).1
  rw [← aux (kids G R Second) (fun _ m => (mem_filter.mp m).2.1)]
  let w := fun D => locks (R ∪ D)
  have inc : (kids G R Second).biUnion gaps ⊆ (kids G R First).biUnion w := by
    apply biUnion_subset.mpr
    intro X h q v
    obtain ⟨_,x,D,d,p,m,y⟩ := mem_filter.mp h
    rw [gapSame a x v m]
    exact mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨branchMem.mpr d.2.1.1,d⟩,y⟩
  apply (card_le_card inc).trans
  apply card_biUnion_le.trans
  have hw : ∀ D ∈ kids G R First, (w D).card = 2 := fun D m => (firstBox a (mem_filter.mp m).2).2
  rw [sum_congr rfl hw,sum_const,smul_eq_mul,mul_comm]

end
end BES.Seven
end
