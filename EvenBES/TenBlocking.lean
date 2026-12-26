module
public import TenFree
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

def Blocked (L : Fam α) (p : Finset α) :=
  ∃ T, Component L T ∧ T.card = 3 ∧ p ∈ near T

lemma obstacle (a : Clean L) (n : p ∉ shadow L) (o : ¬ Can L p) (y : p ∈ near L) :
    Blocked L p := by
  obtain ⟨S,s,k⟩ := getBox ((nr.mp y).resolve_left (fun w => n ((shOne a.a).mpr w)))
  obtain ⟨e,m⟩ := s.t.1
  obtain ⟨T,t,u⟩ := componentExists a.a (s.sub m)
  obtain ⟨q,v⟩ := selfMeet a.a (singleton_subset_iff.mpr (s.sub m)) (singleton_nonempty e)
  have sub := absorb t.closed (shortBranch a.a s.sub s.t (.inr s.c)) s.sub
    ⟨q,mem_inter.mpr ⟨shadowMono (singleton_subset_iff.mpr u) v,shadowMono (singleton_subset_iff.mpr m) v⟩⟩
  have c := (compBound a t).2.1
  have := card_le_card sub
  have := s.c
  have z : T.card ≠ 2 := fun h => o ⟨T,⟨t,h⟩,mem_sdiff.mpr ⟨allMono sub k,fun w => n (shadowMono t.sub w)⟩⟩
  exact ⟨T,t,by omega,nr.mpr (.inr ((show Box T S 2 from ⟨sub,s.t,s.c⟩).wit k))⟩

lemma zoneT (a : Clean L) (t : Model m L) (n : ℕ) (b : Component L B) (c : B.card = 3) :
    Disjoint B (t.zone n) := by
  apply disjoint_union_right.mpr
  constructor
  · exact apart a.a b t.first.1.1 (fun e => by rw [e,t.first.1.2] at c;contradiction)
  apply disjoint_left.mpr
  intro e v w
  obtain ⟨x,y,u⟩ := mem_biUnion.mp w
  have z := (t.spec (packOK _ _ _ y)).1
  exact disjoint_left.mp (apart a.a b z.1 (fun k => by rw [k,z.2] at c;contradiction)) v u

lemma Req.notBlocked (w : t.Req U j) (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (l : 2 ≤ j) (s : j = 3 → 4 ≤ (Tree.pack t.ok 3).card) :
    ¬ Blocked L (t.pair (Tree.key U)) := by
  rintro ⟨T,b,c,v⟩
  have y : Box L T 3 := ⟨b.sub,(compBound a b).2.2.1,c⟩
  have k := mem_powersetCard.mpr (nv v)
  by_cases z : 4 ≤ j
  · exact w.largeBan a h hm z y k rfl (by omega) (by omega) (zoneT a t _ b c)
  by_cases e : j=3
  · obtain ⟨S,g,r,m,_⟩ := w.zone a h (n:=3) (i:=9) (by omega) (by omega) (by omega)
      (by have := s e;omega) (by omega) rfl
    exact Box.forbid a.a y g (Disjoint.mono_right m (zoneT a t _ b c)) rfl k r
  obtain ⟨g,r⟩ := w.box a h
  have u := (Box.add a.a y g (Disjoint.mono_right (w.inc le_rfl) (zoneT a t _ b c)) (by omega) k r).1
  have := (a.ban _ u.sub u.t).2
  have := u.c
  omega

lemma Req.missFree (w : t.Req U j) (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (l : 2 ≤ j) (s : j = 3 → 4 ≤ (Tree.pack t.ok 3).card)
    (n : ¬ t.ok (Tree.key U)) : t.pair (Tree.key U) ∉ near L :=
  fun v => w.notBlocked a h hm l s (obstacle a (w.shadowFree a h hm l) n v)

lemma blockOne (a : Clean L) (g : Box L S 7) (d : ∀ T, Component L T → T.card = 3 → Disjoint T S)
    (x : p ∈ allP S) (y : q ∈ allP S) (b : Blocked L p) (c : Blocked L q)
    (f : p ∉ shadow L) : p = q := by
  obtain ⟨T,t,o,u⟩ := b
  obtain ⟨J,j,k,v⟩ := c
  have bj : Box L J 3 := ⟨j.sub,(compBound a j).2.2.1,k⟩
  by_cases e : T=J
  · subst T
    exact Box.only a.a g bj (d J j k).symm (by decide) x (mem_powersetCard.mpr (nv u)) y
      (mem_powersetCard.mpr (nv v))
  obtain ⟨W,w,r⟩ := getBox ((nr.mp u).resolve_left (fun z =>
    f ((shOne a.a).mpr (witnessUp t.sub z))))
  have b' := (Box.add a.a g (liftBox w t.sub) (Disjoint.mono_right w.sub (d T t o).symm)
    (by decide) x r).1
  exact (Box.forbid a.a b' bj (disjoint_union_left.mpr
    ⟨(d J j k).symm,Disjoint.mono_left w.sub (apart a.a t j e)⟩) rfl
    (allMono subset_union_left y) (mem_powersetCard.mpr (nv v))).elim

end Model
end
end BES.Ten
end
