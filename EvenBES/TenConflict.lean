module
public import TenPath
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

lemma Req.out (w : t.Req U j) (a : Clean L) (h : Ordinary m L) (l : 2 ≤ j) :
    t.pair (Tree.key U) ∉ allP t.R := by
  intro y
  obtain ⟨g,s,c⟩ := t.request w.1 w.2.1
  have b := w.num
  have k := w.2.1
  have r := realize a h g (by omega)
  have u := (mem_powersetCard.mp y).1
  rw [← t.baseEq] at u
  have sub := (image_subset_image_iff_of_injOn r.inj s (show Tree.base ⊆ pts (prev U) from subset_union_left)).mp u
  have z := w.key.before.2
  have ne : prev U ≠ ∅ := by intro e;rw [e,card_empty] at b;omega
  rw [legal,ite_eq_right ne] at z
  exact (mem_sdiff.mp z).2 (mem_union_left _ (mem_powersetCard.mpr ⟨sub,c⟩))

lemma Req.largeBan (w : t.Req U j) (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (l : 4 ≤ j) (b : Box L B i) (u : t.pair (Tree.key U) ∈ allP B) (o : i%2=1)
    (z : i ≤ 2*j-1) (sm : j = 4 → i ≤ 5) (d : Disjoint B (t.zone (j-1))) : False := by
  have r := w.2.1
  obtain ⟨f,g,y⟩ := w.path a h le_rfl (by omega)
  let F := fun k => B ∪ f (k-i)
  have mono : Monotone F := fun _ _ e => union_subset_union Subset.rfl (g (Nat.sub_le_sub_right e _))
  have run : ∀ k, 2*j-1+i ≤ k → k ≤ 12*m → k-i ≤ reach m (2*j-1) → k%2=0 → Span L (F k) k := by
    intro k x e v q
    obtain ⟨b',u',s,_⟩ := y (k-i) (by omega) (v.trans (w.large l)) (by omega) (by omega)
    have t' := (spanBox b).join (spanBox b') (Disjoint.mono_right s d) u u'
    rwa [Nat.add_sub_of_le (show i ≤ k by omega)] at t'
  by_cases v : j = 4
  · rw [reach,ite_eq_left (by omega)] at run
    have u := run 12 (by omega) (by omega) (by omega) rfl
    exact lt_irrefl _ (u.force a.a le_rfl).2
  apply noRun (i:=2*j-1+i) h (by omega) (by omega) (by omega) F mono
  intro k x e u' q
  exact run k x e (by rw [reach,ite_eq_right (by omega)];omega) q

def arms (t : Model m L) (n : ℕ) := (Tree.pack t.ok n).biUnion t.piece
lemma armRoot (a : Clean L) (t v : Model m L) (n : ℕ) : Disjoint t.R (v.arms n) := by
  apply disjoint_left.mpr
  intro e u y
  obtain ⟨p,m,k⟩ := mem_biUnion.mp y
  have d := (v.spec (packOK v.ok n _ m)).1
  exact disjoint_left.mp (apart a.a t.first.1.1 d.1 (by
    intro eq;have := t.first.1.2;rw [eq,d.2] at this;contradiction)) u k
lemma zoneDis (a : Clean L) (e : t.R ≠ v.R) (d : Disjoint (t.arms j) (v.arms i)) :
    Disjoint (t.zone j) (v.zone i) :=
  disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨apart a.a t.first.1.1 v.first.1.1 e,armRoot a t v _⟩,
    disjoint_union_right.mpr ⟨(armRoot a v t _).symm,d⟩⟩
lemma armMono (t : Model m L) (l : i ≤ j) : t.arms i ⊆ t.arms j :=
  biUnion_subset_biUnion_of_subset_left _ (packingMono l)
lemma Req.inc (w : t.Req U j) (l : j-1 ≤ i) : t.sys (prev U) ⊆ t.zone i :=
  t.mono (w.pred.trans (packingMono l))
lemma Req.common (w : t.Req U j) (y : v.Req W₀ i)
    (a : Clean L) (h : Ordinary m L) (l : 2 ≤ j)
    (d : Disjoint (t.arms (j-1)) (v.arms (i-1))) (e : t.R = v.R)
    (eq : t.pair (Tree.key U) = v.pair (Tree.key W₀)) : False := by
  obtain ⟨s,x⟩ := w.box a h
  obtain ⟨b,k⟩ := y.box a h
  have sub : t.sys (prev U) ∩ v.sys (prev W₀) ⊆ t.R := by
    intro r m
    obtain ⟨u,z⟩ := mem_inter.mp m
    by_contra n
    exact disjoint_left.mp d ((mem_union.mp (w.inc le_rfl u)).resolve_left n)
      ((mem_union.mp (y.inc le_rfl z)).resolve_left (by rwa [← e]))
  obtain ⟨r,m⟩ := (rootBox a t.first.1).t.1
  have ne : (t.sys (prev U) ∩ v.sys (prev W₀)).Nonempty :=
    ⟨r,mem_inter.mpr ⟨mem_union_left _ m,mem_union_left _ (e ▸ m)⟩⟩
  have := w.2.1
  have := y.2.1
  have := card_union_le (t.sys (prev U)) (v.sys (prev W₀))
  have z := (uncross h.adm s.sub b.sub s.t b.t ne (by have := s.c;have := b.c;omega)).2.2.1
  apply w.out a h l
  apply allMono sub
  apply mem_powersetCard.mpr
  rw [z]
  rw [← eq] at k
  exact ⟨subset_inter (mem_powersetCard.mp x).1 (mem_powersetCard.mp k).1,(mem_powersetCard.mp x).2⟩

lemma Req.conflict (w : t.Req U j) (y : v.Req W₀ i)
    (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) (l : i ≤ j)
    (ne : t.D ≠ v.D) (d : Disjoint (t.arms (j-1)) (v.arms (min (j-1) (max 2 (i-1)))))
    (grow : j = 3 → i = 2 → 2 ≤ (Tree.pack v.ok 2).card)
    (eq : t.pair (Tree.key U) = v.pair (Tree.key W₀)) : False := by
  have ip := y.num
  by_cases one : j = 1
  · have x := oneKey w.key ((qry.mp w.1).1.2.trans one)
    have z := oneKey y.key ((qry.mp y.1).1.2.trans (by omega))
    rw [x,z] at eq
    have r := t.seedGap
    change t.pair Tree.seed ∈ gaps t.D at r
    rw [eq] at r
    exact disjoint_left.mp (gapPW a t.first.2.1 v.first.2.1 ne) r v.seedGap
  by_cases e : t.R = v.R
  · exact w.common y a h (by omega) (Disjoint.mono_right (v.armMono (by omega)) d) e eq
  have dis := zoneDis a e d
  obtain ⟨s,x⟩ := w.box a h
  obtain ⟨b,k⟩ := y.box a h
  rw [← eq] at k
  have ds := Disjoint.mono (w.inc le_rfl) (y.inc (by omega)) dis
  by_cases z : 4 ≤ j
  · by_cases both : j = 4 ∧ i = 4
    · obtain ⟨rfl,rfl⟩ := both
      change Disjoint (t.zone 3) (v.zone 3) at dis
      obtain ⟨f,mf,uf⟩ := w.path a h (n:=3) le_rfl (by omega)
      obtain ⟨g,mg,ug⟩ := y.path a h (n:=3) le_rfl (by omega)
      have fs : 23 ≤ 1+2*(Tree.pack t.ok 3).card := w.large le_rfl
      have gs : 23 ≤ 1+2*(Tree.pack v.ok 3).card := y.large le_rfl
      have join : ∀ r s, 7 ≤ r → r ≤ 23 → r%2=1 → 7 ≤ s → s ≤ 23 → s%2=1 →
          Span L (f r ∪ g s) (r+s) := by
        intro r s p q o z u j
        obtain ⟨ff,i₁,b₁,_⟩ := uf r p (by omega) (by omega) o
        obtain ⟨gg,i₂,b₂,_⟩ := ug s z (by omega) (by omega) j
        rw [← eq] at i₂
        exact (spanBox ff).join (spanBox gg) (Disjoint.mono b₁ b₂ dis) i₁ i₂
      exact noPairRun h hm (join 11 13 (by decide) (by decide) rfl (by decide) (by decide) rfl)
        (join 17 19 (by decide) (by decide) rfl (by decide) (by decide) rfl)
        (union_subset_union (mf (by decide : 11 ≤ 17)) (mg (by decide : 13 ≤ 19)))
    exact w.largeBan a h hm z b k (by omega) (by omega) (by omega)
      (Disjoint.mono_left (y.inc (by omega)) dis.symm)
  by_cases small : j ≤ 2 ∨ i = 1
  · have u := (Box.add a.a s b ds (by omega) x k).1
    have := a.ban _ u.sub u.t
    have := u.c
    omega
  have tj : j = 3 := by omega
  subst j
  have size := (smallRows t.seedOK w.2.2 le_rfl).2.1
  obtain ⟨S,g,r,m,_⟩ := w.zone a h (n:=2) (i:=7) le_rfl (by omega) (by decide) (by omega) (by omega) rfl
  have z' : 2 ≤ (Tree.pack v.ok 2).card := by
    by_cases o : i = 2
    · exact grow rfl o
    have := (smallRows v.seedOK y.2.2 (by omega)).2.1
    omega
  obtain ⟨T,o,p,n,_⟩ := y.zone a h (n:=2) (i:=5) (by omega) (by omega) (by omega) (by omega) (by omega) rfl
  rw [← eq] at p
  rw [show min (3-1) (max 2 (i-1)) = 2 by omega] at dis
  exact Box.forbid a.a g o (Disjoint.mono m n dis) rfl r p

end Model
end
end BES.Ten
end
