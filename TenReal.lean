module
public import TenModel
@[expose] public section
namespace BES.Ten
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}
open BES.Tree
variable {U W₀ P₀ I₀ J₀ : Shape} {x y z : Node}

lemma pointSize (g : Good U) : (pts U).card = 2*U.card+3 := by
  rcases g.sizes with y|rfl
  · exact y.1
  decide
lemma packingMono {d : Node → Prop} (l : i ≤ j) : Tree.pack d i ⊆ Tree.pack d j := by
  intro x h
  obtain ⟨I,⟨g,e⟩,v,rfl⟩ := packMem.mp h
  exact packMem.mpr ⟨_,⟨g,e.trans l⟩,v,rfl⟩
namespace Model
variable {t : Model m L}
def Valid (t : Model m L) (U : Shape) := Good U ∧ U ⊆ Tree.pack t.ok (3*m)
lemma Valid.ok (g : t.Valid U) (h : x ∈ U) : t.ok x := packOK _ _ _ (g.2 h)
lemma Valid.fit (g : t.Valid U) (h : x ∈ U) :
    (Tree.room x).image t.f = V (t.piece x) := by
  obtain ⟨I,m,y⟩ := mem_biUnion.mp (g.2 h)
  exact t.fit x (mem_biUnion.mpr ⟨I,(mem_filter.mp m).1,y⟩) (g.ok h)
lemma Valid.union (g : t.Valid U) (h : t.Valid W₀) : t.Valid (U ∪ W₀) :=
  ⟨g.1.union h.1,union_subset g.2 h.2⟩
lemma Valid.part (g : t.Valid U) (s : W₀ ⊆ U) (h : Good W₀) : t.Valid W₀ :=
  ⟨h,s.trans g.2⟩
lemma validPack (t : Model m L) (l : i ≤ 3*m) : t.Valid (Tree.pack t.ok i) :=
  ⟨packGood _ _,packingMono l⟩
lemma request (t : Model m L) (h : U ∈ query t.ok j) (l : j ≤ 3*m) :
    t.Valid (prev U) ∧ key U ⊆ pts (prev U) ∧ (key U).card = 2 := by
  obtain ⟨⟨g,c⟩,v⟩ := qry.mp h
  have o := g.before
  have := g.sz
  exact ⟨⟨o.1,inPack o.1 v (by omega)⟩,(legalInfo o.2).1,(legalInfo o.2).2.1⟩

structure Realized (t : Model m L) (U : Shape) : Prop where
  box : Box L (t.sys U) (1+2*U.card)
  eq : (pts U).image t.f = V (t.sys U)
  inj : Set.InjOn t.f (pts U)

lemma realize (a : Clean L) (h : Ordinary m L) (v : t.Valid U) (l : 1+2*U.card ≤ 12*m) :
    t.Realized U := by
  obtain ⟨g,w⟩ := v
  induction g with
  | nil =>
    have b := rootBox a t.first.1
    have eq : (pts ∅).image t.f = V t.R := by simpa [pts,babies] using t.baseEq
    have k : t.sys ∅ = t.R := by simp [sys]
    exact ⟨by rw [k];exact b,by rw [k];exact eq,card_image_iff.mp (by rw [eq,b.t.2,b.c];decide)⟩
  | @step I p u y ih =>
    obtain ⟨s,c,n⟩ := legalInfo y
    rw [card_insert_of_notMem n] at l
    have r := ih (by omega) ((subset_insert _ _).trans w)
    have z : t.Valid (insert p I) := ⟨u.step y,w⟩
    have hp := z.ok (mem_insert_self _ _)
    obtain ⟨d,k⟩ := t.spec hp
    have dis : Disjoint (t.sys I) (t.piece p) := by
      refine disjoint_union_left.mpr ⟨t.rootDis a hp,disjoint_left.mpr ?_⟩
      intro e b i
      obtain ⟨q,m,o⟩ := mem_biUnion.mp b
      obtain ⟨bq,gq⟩ := t.spec (z.ok (mem_insert_of_mem m))
      have ne : t.piece q ≠ t.piece p := by
        intro eq
        rw [eq] at gq
        have eq' := gapSame a d gq k
        exact n (((image_eq_image_iff_of_injOn r.inj (u.info m).1 s).mp eq') ▸ m)
      exact disjoint_left.mp (apart a.a bq.1 d.1 ne) o i
    have b := (mem_sdiff.mp k).1
    have o : t.pair p ∈ allP (t.sys I) :=
      mem_powersetCard.mpr ⟨by rw [← r.eq];exact image_mono _ s,(mem_powersetCard.mp b).2⟩
    have sz : 1+2*(insert p I).card = 1+2*I.card+2 := by rw [card_insert_of_notMem n];omega
    have bx := (((spanBox r.box).join (spanBox (diaBox a d)) dis o b).force h.adm (by omega)).1
    have eq : (pts (insert p I)).image t.f = V (t.sys (insert p I)) := by
      have e : pts (insert p I) = pts I ∪ Tree.room p := by
        rw [ptIns,Tree.room,← union_assoc,union_eq_left.mpr s]
      rw [e,image_union,r.eq,z.fit (mem_insert_self _ _),ins];unfold V;rw [union_biUnion]
    refine ⟨by rw [ins,sz];exact bx,eq,card_image_iff.mp ?_⟩
    rw [eq,ins,bx.t.2,bx.c,pointSize z.1,card_insert_of_notMem n]
    omega

lemma inject (a : Clean L) (h : Ordinary m L) (v : t.Valid U) (l : 1+2*U.card ≤ 12*m) :
    Set.InjOn t.piece U := by
  intro x m y n e
  have k := (t.spec (v.ok m)).2
  rw [e] at k
  have o := t.spec (v.ok n)
  exact (image_eq_image_iff_of_injOn (realize a h v l).inj (v.1.info m).1 (v.1.info n).1).mp
    (gapSame a o.1 k o.2)
lemma requestBox (a : Clean L) (h : Ordinary m L) (t : Model m L)
    (w : U ∈ query t.ok j) (l : j ≤ 3*m) :
    Box L (t.sys (prev U)) (2*j-1) ∧ t.pair (key U) ∈ allP (t.sys (prev U)) := by
  obtain ⟨v,s,c⟩ := t.request w l
  have := (qry.mp w).1.1.sz
  have := (qry.mp w).1.2
  have r := realize a h v (by omega)
  rw [show 2*j-1 = 1+2*(prev U).card by omega]
  exact ⟨r.box,mem_powersetCard.mpr ⟨by rw [← r.eq];exact image_mono _ s,
    (card_image_of_injOn (r.inj.mono (show (key U : Set ℕ) ⊆ pts (prev U) from s))).trans c⟩⟩
end Model

end
end BES.Ten
end
