module
public import TenMixed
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
variable {Ξ : Finset (Model m L)}

lemma Cross.off (c : t.Cross B) (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (x : p ∈ locks (t.mix B)) (v : Model m L) : p ∉ v.high := by
  intro z
  obtain ⟨I,b,rfl⟩ := highMem.mp z
  have w := b.1
  obtain ⟨g,y⟩ := w.box a h
  have l := b.2.1
  have k := w.2.1
  have s := (c.five a).1
  have lg := (c.available a h hm x).1
  by_cases e : I.card=2
  · have y' := b.2.2 e
    have near' : v.point I ∈ near L := nr.mpr (.inr
      ((diaBox a (v.spec y').1).wit (mem_sdiff.mp (v.spec y').2).1))
    have gl := w.earlyLock a h (by omega)
    rw [e] at g
    obtain ⟨D,_,_,_,t'⟩ := nearExt a g gl near'
    exact longExt a g gl lg ⟨_,t',subset_union_left⟩
  have ns : ¬ t.mix B ⊆ v.zone (I.card-1) := by
    intro sub
    have out : ∀ A, First L t.R A → A ⊆ t.mix B → A = v.D := by
      intro A f z
      by_contra n
      have d := primaryOff a h hm f n (w.2.2.down (show I.card-1 ≤ I.card by omega)) (by omega)
      obtain ⟨u,m⟩ := (diaBox a f.2.1).t.1
      exact disjoint_left.mp d m (sub (z m))
    exact c.ne ((out B c.b subset_union_right).trans
      (out t.D t.first (subset_union_right.trans subset_union_left)).symm)
  by_cases u : I.card=3
  · rw [u] at g
    exact ns ((sameFive a.a s g x y ((mem_filter.mp (c.extend a h hm).1).2.2 _ x)).subset.trans
      (w.inc le_rfl))
  have ne : ¬ Disjoint (t.mix B) (v.sys (prev I)) := by
    by_cases r : t.R = v.R
    · obtain ⟨q,m⟩ := (rootBox a t.first.1).t.1
      exact fun d => disjoint_left.mp d (mem_union_left _ (mem_union_left _ m)) (mem_union_left _ (r ▸ m))
    have diff : ∀ A, First L t.R A → A ≠ v.D := by
      intro A f eq
      subst A
      exact r (sameRoot a (.inl f) (.inl v.first))
    have sep : Disjoint (t.mix B) (v.zone (I.card-1)) :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_right.mpr
        ⟨apart a.a t.first.1.1 v.first.1.1 r,armRoot a t v _⟩,
        primaryOff a h hm t.first (diff _ t.first) (w.2.2.down (by omega)) (by omega)⟩,
        primaryOff a h hm c.b (diff _ c.b) (w.2.2.down (by omega)) (by omega)⟩
    exact (w.largeBan a h hm (by omega) s (lock x) rfl (by omega) (by omega) sep).elim
  have := card_union_le (t.mix B) (v.sys (prev I))
  obtain ⟨b',_,eq,_⟩ := uncross h.adm s.sub g.sub s.t g.t (not_disjoint_iff_nonempty_inter.mp ne)
    (by have := s.c;have := g.c;omega)
  have p' : v.point I ⊆ V (t.mix B ∩ v.sys (prev I)) := by
    rw [eq];exact subset_inter (mem_powersetCard.mp (lock x)).1 (mem_powersetCard.mp y).1
  exact ns (((mem_filter.mp x).2 _ inter_subset_left b' p').trans (inter_subset_right.trans (w.inc le_rfl)))

def extraPairs (Ξ : Finset (Model m L)) (R : Fam α) :=
  (allP L).filter fun p => ∃ t ∈ Ξ, t.R = R ∧ ∃ B, t.Cross B ∧ p ∈ locks (t.mix B)

lemma extraPW (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) :
    (branches L : Set (Fam α)).PairwiseDisjoint (extraPairs Ξ) := by
  intro R _ S _ n
  apply disjoint_left.mpr
  intro p x y
  obtain ⟨_,t,_,rfl,B,c,k⟩ := mem_filter.mp x
  obtain ⟨_,v,_,rfl,D,g,w⟩ := mem_filter.mp y
  have eq := sameFive a.a (c.five a).1 (g.five a).1 k (lock w) ((mem_filter.mp (c.extend a h hm).1).2.2 _ k)
  have dis : ∀ A, Dia L A → Disjoint t.R A := fun A d => apart a.a t.first.1.1 d.1 (by
    intro e;have := t.first.1.2;rw [e,d.2] at this;contradiction)
  obtain ⟨e,m⟩ := (rootBox a t.first.1).t.1
  have b : e ∈ t.mix B := mem_union_left _ (mem_union_left _ m)
  rw [eq] at b
  exact disjoint_left.mp (disjoint_union_right.mpr ⟨disjoint_union_right.mpr
    ⟨apart a.a t.first.1.1 v.first.1.1 n,dis _ v.first.2.1⟩,dis _ g.b.2.1⟩) m b

lemma extrasPaid (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (f : Guard L C E) (x : t ∈ Ξ) (c : t.Cross B) :
    300 ≤ ∑ p ∈ extraPairs Ξ t.R, bank Ξ C E p := by
  obtain ⟨s,l⟩ := c.five a
  obtain ⟨p,v⟩ := card_pos.mp (show 0 < (locks (t.mix B)).card by omega)
  have k : p ∈ extraPairs Ξ t.R := mem_filter.mpr ⟨allMono s.sub (lock v),t,x,rfl,B,c,v⟩
  exact (c.money a h hm f v).trans (single_le_sum (fun _ _ => Nat.zero_le _) k)

end Model
end
end BES.Ten
end
