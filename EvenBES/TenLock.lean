module
public import TenBlocking
@[expose] public section
namespace BES.Ten
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}
open BES.Tree
variable {U W₀ P₀ I₀ J₀ : Shape} {x y z : Node}
namespace Model
variable {t v : Model m L}

lemma baseOnly (g : Good U) (l : U.card = 1) : U = {Tree.seed} := by
  have n : U ≠ ∅ := by intro e;rw [e,card_empty] at l;omega
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (g.root n)) (by rw [l,card_singleton])).symm
lemma twoMain (g : Good U) (l : U.card = 2) : main U := by
  obtain ⟨x,m,_⟩ := extraLeaf g Good.nil ⟨empty_subset _,fun y => by have := card_le_card y;simp [l] at this⟩
  have e : ∀ y ∈ leaves U, U.erase y = {Tree.seed} := fun _ h => baseOnly (eraseLeaf g h).1
    (by rw [card_erase_of_mem (mem_filter.mp h).1,l])
  refine ⟨g,card_eq_one.mpr ⟨x,?_⟩⟩
  ext y
  rw [mem_singleton]
  refine ⟨fun h => ?_,by rintro rfl;exact m⟩
  by_contra n
  have r : y ∈ U.erase x := mem_erase.mpr ⟨n,(mem_filter.mp h).1⟩
  rw [e x m,← e y h] at r
  exact notMem_erase _ _ r
lemma tipLocks (d : Dia L D) (x : p ∈ gaps D) : p ∈ locks D := by
  obtain ⟨v,n⟩ := mem_sdiff.mp x
  refine mem_filter.mpr ⟨v,?_⟩
  intro S s g u
  by_contra b
  have l := card_lt_card (show S ⊂ D from ⟨s,b⟩)
  have := d.2
  have := card_pos.mpr g.1
  obtain ⟨e,rfl⟩ := card_eq_one.mp (by omega : S.card = 1)
  rw [singleV] at u
  exact n (sh.mpr ⟨(mem_powersetCard.mp v).2,e,singleton_subset_iff.mp s,u⟩)
lemma joinLock (a : Clean L) (s : Box L S i) (b : Box L B 2) (d : Disjoint S B)
    (l : i+2 ≤ 12) (x : p ∈ locks S) (y : p ∈ locks B)
    (w : q ∈ allP (S ∪ B)) (m : q ∉ allP S) (n : q ∉ allP B) : q ∈ locks (S ∪ B) := by
  obtain ⟨f,_,e⟩ := Box.add a.a s b d l (lock x) (lock y)
  refine mem_filter.mpr ⟨w,?_⟩
  intro T v g u
  have k : q ∈ allP T := mem_powersetCard.mpr ⟨u,(mem_powersetCard.mp w).2⟩
  obtain ⟨g₁,g₂,u₁,u₂⟩ := splitTight a.a s.sub b.sub s.t b.t (by rw [f.c];exact l)
    e (mem_powersetCard.mp (lock x)).2 v g (fun r => m (allMono r k)) (fun r => n (allMono r k))
  exact union_subset (((mem_filter.mp x).2 _ inter_subset_right g₁ u₁).trans inter_subset_left)
    (((mem_filter.mp y).2 _ inter_subset_right g₂ u₂).trans inter_subset_left)

lemma Req.earlier (w : t.Req U j) (l : 2 ≤ j) (e : j ≤ 3) :
    t.Req (prev U) (j-1) := by
  obtain ⟨⟨g,c⟩,o⟩ := qry.mp w.1
  have sz := w.num
  have b : main (prev U) := by
    by_cases k : j=2
    · rw [baseOnly g.before.1 (by omega)];exact rootMain
    exact twoMain g.before.1 (by omega)
  exact ⟨qry.mpr ⟨⟨b,by omega⟩,fun _ m => o _ (mem_erase.mp m).2⟩,
    by have := w.2.1;omega,w.2.2.down (by omega)⟩

lemma Req.earlyLock (w : t.Req U j) (a : Clean L) (h : Ordinary m L) (l : j ≤ 3) :
    t.pair (Tree.key U) ∈ locks (t.sys (prev U)) := by
  induction j using Nat.strong_induction_on generalizing U with
  | ind j ih =>
    obtain ⟨b,k⟩ := w.box a h
    have sz := w.num
    by_cases z : j ≤ 1
    · refine mem_filter.mpr ⟨k,?_⟩
      intro S s g _
      have := card_pos.mpr g.1
      have := b.c
      exact (eq_of_subset_of_card_le s (by omega)).symm.subset
    have y := w.earlier (by omega) l
    have r := y.key
    have p := ih (j-1) (by omega) y (by omega)
    obtain ⟨g,s,c⟩ := t.request w.1 w.2.1
    have v := g.ok r.mem
    obtain ⟨d,x⟩ := t.spec v
    have eq : t.sys (prev U) = t.sys (prev (prev U)) ∪ t.piece (Tree.key (prev U)) := by
      rw [← ins,r.back]
    have sep : Disjoint (t.sys (prev (prev U))) (t.piece (Tree.key (prev U))) := by
      apply card_union_eq_card_add_card.mp
      rw [← eq,b.c,(y.box a h).1.c,d.2];omega
    have o := w.outer a h (by omega) r.mem
    rw [eq] at k ⊢
    apply joinLock a (y.box a h).1 (diaBox a d) sep (by omega) p (tipLocks d x) k _ o
    intro m
    have sub : prev (prev U) ⊆ prev U := erase_subset _ _
    have q := (mem_powersetCard.mp m).1
    have g' := g.part sub r.before.1
    have b' := realize a h g' (by have := r.sz;have := w.2.1;omega)
    rw [← b'.eq] at q
    have y' := realize a h g (by have := w.2.1;omega)
    have v' := (image_subset_image_iff_of_injOn y'.inj s (ptMono sub)).mp q
    have h' := r.before.1.step (Tree.down w.key.before.2 sub v')
    have u := w.key.minimal h' (mem_insert_self _ _)
    have i := card_le_card u
    have := card_insert_le (Tree.key U) (prev (prev U))
    have := r.sz
    have := w.key.sz
    omega

lemma Req.long (w : t.Req U 3) (a : Clean L) (h : Ordinary m L) : Long L (t.pair (Tree.key U)) := by
  have x := w.earlyLock a h le_rfl
  obtain ⟨b,k⟩ := w.box a h
  have c := (smallRows t.seedOK w.2.2 le_rfl).2.1
  obtain ⟨S,g,r,ms,n⟩ := w.zone a h (n:=2) (i:=7) le_rfl (by have := w.2.1;omega)
    (by decide) (by omega) (by have := w.2.1;omega) rfl
  refine ⟨_,b,x,_,g,n,?_⟩
  have l : prev U ⊆ Tree.pack t.ok 2 := w.pred
  obtain ⟨p,z,o⟩ := exists_mem_notMem_of_card_lt_card (show (prev U).card < (Tree.pack t.ok 2).card by
    have := w.num;omega)
  have eq := eq_of_subset_of_card_le (insert_subset z l)
    (by rw [card_insert_of_notMem o,c];have := w.num;omega)
  have sub : S \ t.sys (prev U) ⊆ t.piece p := by
    change S ⊆ t.sys (Tree.pack t.ok 2) at ms
    rw [← eq,ins] at ms
    exact fun _ y => (mem_union.mp (ms (mem_sdiff.mp y).1)).resolve_left (mem_sdiff.mp y).2
  intro y
  have v := t.validPack (show 2 ≤ 3*m by have := w.2.1;omega)
  have u := realize a h v (by have := w.2.1;omega)
  have e := (mem_powersetCard.mp (allMono sub y)).1
  rw [← v.fit z] at e
  have j := (legalInfo w.key.before.2).1
  have i := (image_subset_image_iff_of_injOn u.inj (j.trans (ptMono l))
    (show Tree.room p ⊆ pts (Tree.pack t.ok 2) from union_subset (v.1.info z).1 (bornSub z))).mp e
  have k' : Tree.key U ⊆ p := fun _ m =>
    (mem_union.mp (i m)).resolve_right (fun b => disjoint_left.mp (kidsDis o) b (j m))
  have eq' := eq_of_subset_of_card_le k' (by rw [(v.1.info z).2.1,(legalInfo w.key.before.2).2.1])
  -- A filled request can itself be the extra node only if its depth is at most two.
  obtain ⟨J,⟨a',b'⟩,_,d'⟩ := packMem.mp z
  have := (qry.mp w.1).1.2
  rw [← w.key.uniq a' (eq'.trans d'.symm)] at b'
  omega

end Model
end
end BES.Ten
end
