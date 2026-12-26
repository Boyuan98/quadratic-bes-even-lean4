module
public import TenSeparate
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

lemma Req.unique (w : t.Req U j) (y : t.Req W₀ i) (a : Clean L) (h : Ordinary m L)
    (e : t.pair (Tree.key U) = t.pair (Tree.key W₀)) : U = W₀ := by
  obtain ⟨g,s,_⟩ := t.request w.1 w.2.1
  obtain ⟨k,b,_⟩ := t.request y.1 y.2.1
  have := w.num
  have := y.num
  have := w.2.1
  have := y.2.1
  have := card_union_le (prev U) (prev W₀)
  have r := realize a h (g.union k) (by omega)
  exact w.key.uniq y.key ((image_eq_image_iff_of_injOn r.inj
    (s.trans (ptMono subset_union_left)) (b.trans (ptMono subset_union_right))).mp e)

lemma Req.outer (w : t.Req U j) (a : Clean L) (h : Ordinary m L)
    (l : 2 ≤ j) (m' : x ∈ prev U) : t.pair (Tree.key U) ∉ allP (t.piece x) := by
  intro z
  obtain ⟨g,s,c⟩ := t.request w.1 w.2.1
  have b := w.num
  have := w.2.1
  have r := realize a h g (by omega)
  have u := (mem_powersetCard.mp z).1
  rw [← g.fit m'] at u
  have sub := (image_subset_image_iff_of_injOn r.inj s
    (show Tree.room x ⊆ pts (prev U) from union_subset (g.1.info m').1 (bornSub m'))).mp u
  have y := w.key.before.2
  rw [legal,ite_eq_right (by intro e;rw [e,card_empty] at b;omega)] at y
  exact (mem_sdiff.mp y).2 (mem_union_right _ (mem_biUnion.mpr ⟨x,m',mem_powersetCard.mpr ⟨sub,c⟩⟩))

lemma Req.shadowFree (w : t.Req U j) (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) (l : 2 ≤ j) :
    t.pair (Tree.key U) ∉ shadow L := by
  intro r
  obtain ⟨S,s,x⟩ := getBox ((shOne a.a).mp r)
  obtain ⟨e,c⟩ := card_eq_one.mp s.c
  subst S
  obtain ⟨b,k⟩ := w.box a h
  by_cases d : Disjoint {e} (t.zone (j-1))
  · by_cases z : 4 ≤ j
    · exact w.largeBan a h hm z s x rfl (by omega) (by omega) d
    have g := (Box.add a.a b s (Disjoint.mono_left (w.inc le_rfl) d.symm) (by omega) k x).1
    have := a.ban _ g.sub g.t
    have := g.c
    omega
  have z : e ∈ t.zone (j-1) := by simpa using d
  rcases mem_union.mp z with v|v
  · exact w.out a h l (allMono (singleton_subset_iff.mpr v) x)
  obtain ⟨q,y,i⟩ := mem_biUnion.mp v
  obtain ⟨J,⟨g,c⟩,o,rfl⟩ := packMem.mp y
  have p := w.2.1
  have u := w.num
  have t' := (t.request w.1 p).1
  have b' : t.Valid J := ⟨g.1,inPack g.1 o (by omega)⟩
  have := card_union_le (prev U) J
  have v' := realize a h (t'.union b') (by omega)
  have z' := (mem_powersetCard.mp (allMono (singleton_subset_iff.mpr i) x)).1
  rw [← b'.fit g.mem] at z'
  have sub := (image_subset_image_iff_of_injOn v'.inj
    ((legalInfo w.key.before.2).1.trans (ptMono subset_union_left))
    ((show Tree.room (Tree.key J) ⊆ pts J from union_subset (g.1.info g.mem).1
      (bornSub g.mem)).trans (ptMono subset_union_right))).mp z'
  by_cases n : Tree.key J ∈ prev U
  · exact w.outer a h l n (allMono (singleton_subset_iff.mpr i) x)
  have k' : Tree.key U ⊆ Tree.key J := fun _ m =>
    (mem_union.mp (sub m)).resolve_right (fun z => disjoint_left.mp (kidsDis n) z ((legalInfo w.key.before.2).1 m))
  have eq := w.key.uniq g (eq_of_subset_of_card_le k' (by
    rw [(legalInfo w.key.before.2).2.1,(legalInfo g.before.2).2.1]))
  rw [← eq,(qry.mp w.1).1.2] at c
  omega

lemma diaHit (a : Clean L) (s : Box L S 3) (d : Dia L D)
    (nd : ¬ Disjoint S D) (v : p ∈ gaps D) : p ∈ shadow L := by
  have g := diaBox a d
  have y := (Box.over a.a s g (by decide) nd).2.1
  have c := card_union_add_card_inter S D
  have k := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp nd)
  have := (a.ban _ (union_subset s.sub g.sub) y).1
  have l := card_le_card (show S ∩ D ⊆ D from inter_subset_right)
  have cs := s.c
  have cd := d.2
  have sub : D ⊆ S := by
    have e := eq_of_subset_of_card_le (show S ∩ D ⊆ D from inter_subset_right) (by omega)
    exact e ▸ (show S ∩ D ⊆ S from inter_subset_left)
  obtain ⟨e,eq⟩ := card_eq_one.mp (show (S \ D).card = 1 by rw [card_sdiff_of_subset sub,cs,cd])
  have u : D ∪ {e} = S := by rw [← eq,union_sdiff_of_subset sub]
  have es : e ∈ S := u ▸ mem_union_right _ (mem_singleton_self _)
  have en : e ∉ D := (mem_sdiff.mp (show e ∈ S \ D by rw [eq];simp)).2
  have t := counts D {e}
  rw [u,g.t.2,s.t.2,singleV,a.a.1 _ (s.sub es),cd,cs] at t
  have m : (V D ∩ e).card = 2 := by omega
  have sh : V D ∩ e ∈ shadow {e} := sh.mpr ⟨m,e,mem_singleton_self _,inter_subset_right⟩
  have w : V D ∩ e ∈ gaps D := mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,m⟩,
    fun z => en (d.1.closed e (s.sub es) ⟨_,mem_inter.mpr ⟨z,sh⟩⟩)⟩
  rw [gapSame a d v w]
  exact shadowMono (singleton_subset_iff.mpr (s.sub es)) sh

lemma Req.threeExt (w : t.Req U j) (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (l : 4 ≤ j) (s : Box L S 3) (x : t.pair (Tree.key U) ∈ allP S) : Ext L S 5 := by
  by_contra n
  have eq : ∀ T, Box L T 3 → ¬ Disjoint S T → S = T := by
    intro T g d
    by_contra e
    exact n ⟨_,triUnion a s g e d,subset_union_left⟩
  have := w.2.1
  have sz := (smallRows t.seedOK w.2.2 (by omega)).2.1
  have d : Disjoint S (t.R ∪ t.D) := by
    by_contra bad
    have e := eq _ (firstBox a t.first).1 bad
    apply n
    rw [e]
    have g := t.validPack (show 2 ≤ 3*m by omega)
    obtain ⟨f,_,b,y⟩ := ladder g.1 rootMain.1 (singleton_subset_iff.mpr
      (inPack rootMain.1 (d:=t.ok) (by simpa [Tree.OK] using t.seedOK) (by decide) (mem_singleton_self _)))
    have c := y 2 (by decide) (by omega)
    have u := (realize a h (g.part (b 2).2.1 (b 2).2.2) (by omega)).box
    rw [c] at u
    exact ⟨_,u,union_subset subset_union_left (by rw [← t.startD a];exact t.sub ((b 2).1 (mem_singleton_self _)))⟩
  apply w.largeBan a h hm l s x rfl (by omega) (by omega)
  apply disjoint_left.mpr
  intro e m y
  rcases mem_union.mp y with b|b
  · exact disjoint_left.mp d m (mem_union_left _ b)
  obtain ⟨q,v,r⟩ := mem_biUnion.mp b
  obtain ⟨J,i,z,rfl,k,_⟩ := packReq (w.2.2.down (by omega)) (by omega) v
  by_cases c : i=1
  · rw [oneKey z.key ((qry.mp z.1).1.2.trans c),t.startD a] at r
    exact disjoint_left.mp d m (mem_union_right _ r)
  obtain ⟨g,p⟩ := t.spec (packOK _ _ _ v)
  have := z.num
  exact z.shadowFree a h hm (by omega) (diaHit a s g (fun dis => disjoint_left.mp dis m r) p)

end Model
end
end BES.Ten
end
