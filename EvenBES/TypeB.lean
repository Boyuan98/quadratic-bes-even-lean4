module
public import TypeA
@[expose] public section
namespace BES.TypeB
open Finset Chains Block
variable {α ι : Type} [DecidableEq α] {k : ℕ}
variable {G S T K J A B : Fam α} {p q x : Finset α}

-- Two augmented tight sides cannot share an edge: the common tight part
-- would have to span the interface and hence contain a protected kernel.
lemma exclude (a : Adm k G) (hs : S ⊆ G) (ht : T ⊆ G)
    (s : Tight S) (t : Tight T) (i : p ⊆ V S) (j : p ⊆ V T)
    (force : Forces S p K) (out : ¬ K ⊆ T) (b : S.card + T.card ≤ k) :
    Disjoint S T := by
  by_contra bad
  obtain ⟨u,_,e,_⟩ := uncross a hs ht s t (not_disjoint_iff_nonempty_inter.mp bad)
    ((card_union_le _ _).trans b)
  exact out ((force _ inter_subset_left u (by rw [e];exact subset_inter i j)).trans inter_subset_right)

structure Aug (G S : Fam α) (p : Finset α) (K A : Fam α) : Prop where
  old : S ⊆ A
  sub : A ⊆ G
  tight : Tight A
  force : Forces A p K

theorem merge (a : Adm k G) (i : p ⊆ V S)
    (core : J ⊆ S) (nj : J.Nonempty) (t : Piece G T K p q) (d : Disjoint S T)
    (u : Aug G S p J A) (w : Aug G T p K B) (v : Forces B q K)
    (b : A.card + B.card ≤ k) :
    Disjoint A B ∧ Aug G (S ∪ T) q K (A ∪ B) ∧ A.card + B.card < k := by
  have noJ : ¬ J ⊆ T := by
    intro h
    obtain ⟨e,m⟩ := nj
    exact disjoint_left.mp d (core m) (h m)
  have l := card_le_card w.old
  have ap := i.trans (monoV u.old)
  have bp := t.pin.trans (monoV w.old)
  have at' := exclude a u.sub t.sub u.tight t.tight ap t.pin u.force noJ (by omega)
  have noK : ¬ K ⊆ A := by
    intro h
    obtain ⟨e,m⟩ := t.kt.1
    exact disjoint_left.mp at' (h m) (t.core m)
  have sep := (exclude a w.sub u.sub w.tight u.tight bp ap w.force noK (by omega)).symm
  have z := card_le_card (subset_inter ap bp)
  have pc := t.left
  obtain ⟨ab,small,c⟩ := glue a u.sub w.sub u.tight w.tight sep b (by omega)
  have qout : ¬ q ⊆ V A := by
    intro y
    have eqp := eq_of_subset_of_card_le (subset_inter ap bp) (by omega)
    have eqq := eq_of_subset_of_card_le (subset_inter y (t.qin.trans (monoV w.old))) (by rw [c,t.right])
    exact t.diff (eqp.trans eqq.symm)
  refine ⟨sep,⟨union_subset_union u.old w.old,union_subset u.sub w.sub,ab,?_⟩,small⟩
  intro R h r m
  have n : (R ∩ B).Nonempty := by
    by_contra bad
    apply qout
    have inc : R ⊆ A := fun e he => (mem_union.mp (h he)).resolve_right
      (fun hb => bad ⟨e,mem_inter.mpr ⟨he,hb⟩⟩)
    exact m.trans (monoV inc)
  have bound := (card_le_card (union_subset h subset_union_right)).trans
    ((card_union_le _ _).trans b)
  obtain ⟨tt,_,eq,_⟩ := uncross a (h.trans (union_subset u.sub w.sub)) w.sub r w.tight n bound
  have qpart : q ⊆ V (R ∩ B) := by rw [eq]; exact subset_inter m (t.qin.trans (monoV w.old))
  exact (v (R ∩ B) inter_subset_right tt qpart).trans inter_subset_left

-- If a reserve-only subfamily spans a forbidden mark, equality forces
-- a complete attachment, giving a short witness for that mark.
structure Stock (G F : Fam α) (R : Finset (Fam α)) : Prop where
  small : ∀ W ∈ R, W.card = 1 ∨ W.card = 2
  tight : ∀ W ∈ R, Tight W
  sub : ∀ W ∈ R, W ⊆ G
  dis : ∀ W ∈ R, Disjoint F W
  attach : ∀ W ∈ R, (V F ∩ V W).card = 2
  fullNew : ∀ W ∈ R, ∀ e ∈ W, V W \ V F ⊆ e
  fresh : ∀ W ∈ R, ∀ Z ∈ R, W ≠ Z → Disjoint (V W \ V F) (V Z \ V F)
  distinct : (R : Set (Fam α)).PairwiseDisjoint id

variable {R : Finset (Fam α)}
def mass (R : Finset (Fam α)) := ∑ W ∈ R, W.card

lemma weight (r : Stock G T R) :
    (T ∪ R.biUnion id).card = T.card + mass R := by
  have d : Disjoint T (R.biUnion id) := by
    apply disjoint_left.mpr
    intro e he h
    obtain ⟨W,m,y⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (r.dis W m) he y
  rw [card_union_of_disjoint d,card_biUnion r.distinct]
  rfl

lemma restrict (r : Stock G T R) {L : Finset (Fam α)} (h : L ⊆ R) : Stock G T L :=
  ⟨fun W m => r.small W (h m),fun W m => r.tight W (h m),
    fun W m => r.sub W (h m),fun W m => r.dis W (h m),
    fun W m => r.attach W (h m),fun W m => r.fullNew W (h m),
    fun W m Z n => r.fresh W (h m) Z (h n),fun _ m _ n => r.distinct (h m) (h n)⟩

lemma support (r : Stock G T R) :
    ((R.biUnion (fun W => V W \ V T))).card = mass R := by
  have d : (R : Set (Fam α)).PairwiseDisjoint (fun W => V W \ V T) :=
    fun W m Z n => r.fresh W m Z n
  rw [card_biUnion d]
  apply sum_congr rfl
  intro W m
  rw [card_sdiff,r.attach W m,(r.tight W m).2]
  omega

lemma stockTight (a : Adm k G) (t : Tight T) (h : T ⊆ G)
    (r : Stock G T R) (b : T.card + mass R ≤ k) :
    Tight (T ∪ R.biUnion id) ∧ T ∪ R.biUnion id ⊆ G := by
  have sub := union_subset h (show R.biUnion id ⊆ G from biUnion_subset.mpr r.sub)
  have ne := t.1.mono (show T ⊆ T ∪ R.biUnion id from subset_union_left)
  have size := weight r
  have l := (a.2 _ sub ne (by omega)).1
  have inc : V (T ∪ R.biUnion id) ⊆ V T ∪ R.biUnion (fun W => V W \ V T) := by
    intro x hx
    by_cases m : x ∈ V T
    · exact mem_union_left _ m
    obtain ⟨e,he,y⟩ := mem_biUnion.mp hx
    have o := (mem_union.mp he).resolve_left (fun z => m (edgeV z y))
    obtain ⟨W,u,v⟩ := mem_biUnion.mp o
    exact mem_union_right _ (mem_biUnion.mpr ⟨W,u,mem_sdiff.mpr ⟨edgeV v y,m⟩⟩)
  have w := (card_le_card inc).trans (card_union_le _ _)
  rw [support r,t.2] at w
  exact ⟨⟨ne,by omega⟩,sub⟩


theorem stockForce (a : Adm k G) (t : Piece G T K p q) (r : Stock G T R)
    (b : T.card + mass R ≤ k) (far : p ∉ near G) :
    Forces (T ∪ R.biUnion id) p K := by
  intro Z h z pin
  have allsub := (stockTight a t.tight t.sub r b).2
  by_cases hit : (Z ∩ T).Nonempty
  · have bound := card_le_card (union_subset h subset_union_left)
    rw [weight r] at bound
    obtain ⟨u,_,e,_⟩ := uncross a (h.trans allsub) t.sub z t.tight hit (bound.trans b)
    have j : p ⊆ V (Z ∩ T) := by rw [e]; exact subset_inter pin t.pin
    exact (t.first (Z ∩ T) inter_subset_right u j).trans inter_subset_left
  classical
  let L := R.filter (fun W => (Z ∩ W).Nonempty)
  have l := restrict r (show L ⊆ R from filter_subset _ _)
  have inc : Z ⊆ L.biUnion id := by
    intro e m
    have o := (mem_union.mp (h m)).resolve_left (fun n => hit ⟨e,mem_inter.mpr ⟨m,n⟩⟩)
    obtain ⟨W,u,v⟩ := mem_biUnion.mp o
    exact mem_biUnion.mpr ⟨W,mem_filter.mpr ⟨u,⟨e,mem_inter.mpr ⟨m,v⟩⟩⟩,v⟩
  have newSub : L.biUnion (fun W => V W \ V T) ⊆ V Z \ V T := by
    apply biUnion_subset.mpr
    intro W u
    obtain ⟨e,m⟩ := (mem_filter.mp u).2
    obtain ⟨m1,m2⟩ := mem_inter.mp m
    intro y hy
    exact mem_sdiff.mpr ⟨edgeV m1 (l.fullNew W u e m2 hy),(mem_sdiff.mp hy).2⟩
  have nc := card_le_card newSub
  rw [support l,card_sdiff] at nc
  have size : (L.biUnion id).card = mass L := card_biUnion l.distinct
  have lo := card_le_card inc
  have pc := card_le_card (subset_inter t.pin pin)
  rw [t.left] at pc
  have vz := z.2
  have positive := card_pos.mpr z.1
  have eq := eq_of_subset_of_card_le inc (by omega)
  have same := eq_of_subset_of_card_le (subset_inter t.pin pin) (by rw [t.left]; omega)
  obtain ⟨e,m⟩ := z.1
  obtain ⟨W,u,_⟩ := mem_biUnion.mp (inc m)
  have sub : W ⊆ Z := by rw [eq]; exact subset_biUnion_of_mem id u
  have both := inter_subset_inter (Subset.refl (V T)) (monoV sub)
  have eqW := eq_of_subset_of_card_le both (by rw [l.attach W u]; omega)
  have pw : p ⊆ V W := by rw [same,← eqW]; exact inter_subset_right
  exfalso
  apply far
  rw [nr]
  rcases l.small W u with c|c
  · exact Or.inl ⟨t.left,W,l.sub W u,l.tight W u,c,pw⟩
  · exact Or.inr ⟨t.left,W,l.sub W u,l.tight W u,c,pw⟩
#print axioms merge
#print axioms stockForce
end BES.TypeB
end

@[expose] public section
namespace BES.TypeB
open Finset Chains Block
variable {α : Type} [DecidableEq α] {G T K : Fam α} {p q : Finset α}
  {k : ℕ} {R : Finset (Fam α)}

def single (R : Finset (Fam α)) := ∃ W ∈ R, W.card = 1

theorem spectrum (r : Stock G T R) (n : ℕ) (b : n ≤ mass R)
    (par : n % 2 = 0 ∨ single R) : ∃ L ⊆ R, mass L = n := by
  classical
  induction n using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    by_cases small : n < 2
    · by_cases zero : n = 0
      · exact ⟨∅,empty_subset _,by simp [mass,zero]⟩
      obtain ⟨W,m,w⟩ := par.resolve_left (by omega)
      exact ⟨{W},singleton_subset_iff.mpr m,by simp [mass,w,show n = 1 by omega]⟩
    by_cases two : ∃ W ∈ R, W.card = 2
    · obtain ⟨W,m,w⟩ := two
      have rr := restrict r (erase_subset W R)
      have e : mass (R.erase W) + W.card = mass R :=
        sum_erase_add _ (fun Z : Fam α => Z.card) m
      have aux : (n-2) % 2 = 0 ∨ single (R.erase W) := by
        rcases par with u|⟨Z,z,y⟩
        · left; omega
        have ne : Z ≠ W := by intro eq; subst Z; omega
        exact Or.inr ⟨Z,mem_erase.mpr ⟨ne,z⟩,y⟩
      obtain ⟨L,l,d⟩ := ih (n-2) (by omega) rr (by omega) aux
      have out : W ∉ L := fun h => notMem_erase _ _ (l h)
      refine ⟨insert W L,insert_subset m (l.trans (erase_subset W R)),?_⟩
      unfold mass at *
      rw [sum_insert out,d]; omega
    have ones : ∀ L ⊆ R, mass L = L.card := by
      intro L l
      unfold mass
      rw [sum_congr (s₂ := L) (g := fun _ => 1) rfl
        (fun W m => (r.small W (l m)).resolve_right (fun c => two ⟨W,l m,c⟩))]
      simp
    rw [ones R (Subset.refl _)] at b
    obtain ⟨L,l,c⟩ := exists_subset_card_eq b
    exact ⟨L,l,(ones L l).trans c⟩

theorem options (a : Adm k G) (t : Piece G T K p q) (r : Stock G T R)
    (fp : p ∉ near G) (fq : q ∉ near G) (n : ℕ) (b : n ≤ mass R)
    (par : n % 2 = 0 ∨ single R) (c : T.card + n ≤ k) :
    ∃ A, Aug G T p K A ∧ Forces A q K ∧ A.card = T.card + n := by
  obtain ⟨L,l,d⟩ := spectrum r n b par
  have u := restrict r l
  rw [← d] at c
  obtain ⟨v,w⟩ := stockTight a t.tight t.sub u c
  have rev : Piece G T K q p := ⟨t.sub,t.tight,t.core,t.kt,t.size,t.right,t.left,
    t.diff.symm,t.qin,t.pin,t.last,t.first⟩
  exact ⟨_,⟨subset_union_left,w,v,stockForce a t u c fp⟩,stockForce a rev u c fq,
    (weight u).trans (by rw [d])⟩
#print axioms options
end BES.TypeB
end
