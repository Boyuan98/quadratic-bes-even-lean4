module
public import Lemma52
@[expose] public section
open Finset SimpleGraph
namespace BES.Reserve
open Block Incidence
variable {α : Type} [DecidableEq α] {G B D E K F W X Y : Fam α} {p q : Finset α} {k : ℕ}

-- A link is represented by its two supporting pieces. The first endpoint
-- either covers p or is also a diamond with globally uncovered tip p.
structure Link (G B D X Y : Fam α) (p : Finset α) : Prop where
  b : Component G B
  d : Component G D
  ne : B ≠ D
  x : X ⊆ B
  y : Y ⊆ D
  tx : Tight X
  ty : Tight Y
  pc : p.card = 2
  px : p ⊆ V X
  py : p ⊆ V Y
  kind : X.card = 1 ∨ (X.card = 2 ∧ p ∉ shadow G)
  dy : Y.card = 2
  tip : p ∉ shadow Y

-- No extension, or the extra edge covering a previously missing pair.
def Initial (G K F : Fam α) : Prop :=
  F = K ∨ ∃ e ∈ G, ∃ r : Finset α, r.card = 2 ∧ r ⊆ V K ∧ r ⊆ e ∧
    r ∉ shadow K ∧ F = K ∪ {e}

structure Attached (G K F W : Fam α) (q : Finset α) : Prop where
  sub : W ⊆ G
  sep : Disjoint F W
  tight : Tight W
  pc : q.card = 2
  meets : V W ∩ V F = q
  onKernel : q ⊆ V K
  fresh : (V W \ V F).card = W.card
  shape : (W.card = 1 ∧ q ∈ shadow K) ∨ (W.card = 2 ∧ q ∉ shadow W)
  full : Tight (F ∪ W)

lemma propagate {β : Type} {H : SimpleGraph β} {x y : β} (r : H.Reachable x y)
    (P : β → Prop) (step : ∀ u v, H.Adj u v → P u → P v) (h : P x) : P y := by
  obtain ⟨w⟩ := r
  induction w with
  | nil => exact h
  | cons i _ ih => exact ih (step _ _ i h)

-- A component containing a third branch has an incidence leaving {B,D}.
lemma leave (r : (allPairs G).Reachable (.inl B) (.inl E)) (eb : E ≠ B) (ed : E ≠ D) :
    ∃ T, Component G T ∧ T ≠ B ∧ T ≠ D ∧ ∃ q, q ∈ near T ∧ (q ∈ near B ∨ q ∈ near D) := by
  by_contra bad
  let P : Vertex α → Prop
    | .inl Z => Z = B ∨ Z = D
    | .inr z => z ∈ near B ∨ z ∈ near D
  have step : ∀ u v, (allPairs G).Adj u v → P u → P v := by
    intro u v i hu
    cases u <;> cases v
    · exact False.elim i
    · rename_i A z
      change Component G A ∧ z ∈ near A at i
      change A = B ∨ A = D at hu
      change z ∈ near B ∨ z ∈ near D
      rcases hu with rfl|rfl
      · exact .inl i.2
      · exact .inr i.2
    · rename_i z A
      change Component G A ∧ z ∈ near A at i
      change A = B ∨ A = D
      by_contra! h
      exact bad ⟨A,i.1,h.1,h.2,z,i.2,hu⟩
    · exact False.elim i
  exact (propagate r P step (show B = B ∨ B = D from .inl rfl) : E = B ∨ E = D).elim eb ed

lemma kernel (a : Adm k G) (hk : 8 ≤ k) (l : Link G B D X Y p) :
    X ∪ Y ⊆ G ∧ Tight (X ∪ Y) ∧ (X ∪ Y).card ≤ 4 := by
  have d := Disjoint.mono l.x l.y (apart a l.b l.d l.ne)
  have s := l.kind
  have t := l.dy
  have h := card_le_card (subset_inter l.px l.py)
  have c := l.pc
  have m := l.x.trans l.b.sub
  have n := l.y.trans l.d.sub
  refine ⟨union_subset m n,(glue a m n l.tx l.ty d (by omega) (by omega)).1,?_⟩
  rw [card_union_of_disjoint d]
  omega

lemma exhausted (a : Adm k G) (l : Link G B D X Y p) (cl : Closed G (X ∪ Y)) :
    X = B ∧ Y = D := by
  have full : ∀ A Z : Fam α, Component G A → Z ⊆ A → Z.Nonempty →
      Z ⊆ X ∪ Y → A ⊆ X ∪ Y := by
    intro A Z ca za nz sub
    obtain ⟨r,hr⟩ := selfMeet a (za.trans ca.sub) nz
    exact absorb cl ca.conn ca.sub ⟨r,mem_inter.mpr ⟨shadowMono sub hr,shadowMono za hr⟩⟩
  have u := full B X l.b l.x l.tx.1 subset_union_left
  have v := full D Y l.d l.y l.ty.1 subset_union_right
  have d := apart a l.b l.d l.ne
  constructor
  · refine Subset.antisymm l.x ?_
    intro e he
    exact (mem_union.mp (u he)).resolve_right (fun h => disjoint_left.mp d he (l.y h))
  · refine Subset.antisymm l.y ?_
    intro e he
    exact (mem_union.mp (v he)).resolve_left (fun h => disjoint_left.mp d (l.x h) he)

lemma extra (a : Adm k G) (hk : 8 ≤ k) (l : Link G B D X Y p)
    (cl : Closed G (X ∪ Y)) (m : q ∈ near B ∨ q ∈ near D) :
    q ∈ shadow (X ∪ Y) ∨ (q = p ∧ X.card = 2 ∧ p ∉ shadow G) := by
  obtain ⟨rfl,rfl⟩ := exhausted a l cl
  rw [shadowUnion]
  have byTip : q = p → q ∈ shadow X ∪ shadow Y ∨
      (q = p ∧ X.card = 2 ∧ p ∉ shadow G) := by
    intro eq
    rcases l.kind with c|h
    · obtain ⟨e,rfl⟩ := card_eq_one.mp c
      have pe := l.px
      rw [singleV] at pe
      subst q
      exact .inl (mem_union_left _ (sh.mpr ⟨l.pc,e,mem_singleton_self _,pe⟩))
    · exact .inr ⟨eq,h⟩
  by_cases eq : q = p
  · exact byTip eq
  left
  rcases m with x|y
  · apply mem_union_left
    by_contra n
    have two := notShadow a l.b x n
    rcases l.kind with c|⟨c,u⟩
    · omega
    have w : p ∈ near X := nr.mpr (.inr ⟨l.pc,X,Subset.rfl,l.tx,c,l.px⟩)
    exact u (shadowMono l.b.sub ((orient a l.b (by omega) c x w eq).resolve_left n))
  · have w : p ∈ near Y := nr.mpr (.inr ⟨l.pc,Y,Subset.rfl,l.ty,l.dy,l.py⟩)
    exact mem_union_right _ ((orient a l.d (by omega) l.dy y w eq).resolve_right l.tip)


lemma raw (a : Adm k G) (hk : 8 ≤ k) (l : Link G B D X Y p)
    (r : (allPairs G).Reachable (.inl B) (.inl E)) (eb : E ≠ B) (ed : E ≠ D) :
    ∃ W q, W ⊆ G ∧ Disjoint (X ∪ Y) W ∧ Tight W ∧
      q.card = 2 ∧ q ⊆ V (X ∪ Y) ∧ q ⊆ V W ∧
      ((W.card = 1 ∧ q ∈ shadow (X ∪ Y)) ∨
       (W.card = 2 ∧ q ∉ shadow W ∧ (q ∈ shadow (X ∪ Y) ∨
          (q = p ∧ X.card = 2 ∧ p ∉ shadow G)))) := by
  by_cases cl : Closed G (X ∪ Y)
  · obtain ⟨T,ct,tb,td,q,w,m⟩ := leave r eb ed
    have shape := extra a hk l cl m
    have nc : q ∉ shadow T := by
      intro u
      rcases shape with h|⟨e,_,n⟩
      · rw [shadowUnion] at h
        rcases mem_union.mp h with x|y
        · exact tb (unique ct l.b u (shadowMono l.x x))
        · exact td (unique ct l.d u (shadowMono l.y y))
      · subst q; exact n (shadowMono ct.sub u)
    have v : q ⊆ V (X ∪ Y) := by
      rcases shape with h|⟨e,_⟩
      · obtain ⟨_,f,hf,s⟩ := sh.mp h
        exact s.trans (edgeV hf)
      · subst q; exact l.px.trans (monoV subset_union_left)
    rcases nr.mp w with ⟨c,W,h,t,n,z⟩|⟨c,W,h,t,n,z⟩
    · obtain ⟨e,rfl⟩ := card_eq_one.mp n
      rw [singleV] at z
      exact (nc (sh.mpr ⟨c,e,singleton_subset_iff.mp h,z⟩)).elim
    have d := disjoint_union_left.mpr
      ⟨Disjoint.mono l.x h (apart a l.b ct tb.symm),Disjoint.mono l.y h (apart a l.d ct td.symm)⟩
    exact ⟨W,q,h.trans ct.sub,d,t,c,v,z,.inr ⟨n,fun i => nc (shadowMono h i),shape⟩⟩
  · unfold Closed at cl
    push Not at cl
    obtain ⟨e,he,⟨q,hq⟩,n⟩ := cl
    obtain ⟨s,u⟩ := mem_inter.mp hq
    obtain ⟨c,f,hf,v⟩ := sh.mp s
    obtain ⟨_,g,hg,z⟩ := sh.mp u
    exact ⟨{e},q,singleton_subset_iff.mpr he,by simpa using n,singleT (a.1 e he),
      c,v.trans (edgeV hf),z.trans (edgeV hg),.inl ⟨card_singleton _,s⟩⟩

lemma lift (a : Adm k G) (hk : 8 ≤ k) (sub : K ⊆ G) (t : Tight K) (b : K.card ≤ 4)
    (init : Initial G K F) (u : W ⊆ G) (d : Disjoint K W) (w : Tight W)
    (c : q.card = 2) (v : q ⊆ V K) (z : q ⊆ V W)
    (shape : (W.card = 1 ∧ q ∈ shadow K) ∨ (W.card = 2 ∧ q ∉ shadow W)) :
    Attached G K F W q := by
  have wc : W.card ≤ 2 := by omega
  have eq : V W ∩ V K = q := by
    have l := subset_inter z v
    have i := card_le_card l
    have e := (glue a u sub w t d.symm (by omega) (by omega)).2.2
    exact (eq_of_subset_of_card_le l (by omega)).symm
  have data : F ⊆ G ∧ Tight F ∧ F.card ≤ 5 ∧ K ⊆ F ∧ Disjoint F W := by
    rcases init with rfl|⟨e,he,r,rc,rv,re,rn,rfl⟩
    · exact ⟨sub,t,by omega,Subset.rfl,d⟩
    have ds : Disjoint K {e} := by
      have out : e ∉ K := fun h => rn (sh.mpr ⟨rc,e,h,re⟩)
      simpa using out
    have n : e ∉ W := by
      intro m
      have rq := subset_inter (re.trans (edgeV m)) rv
      rw [eq] at rq
      have requal := eq_of_subset_of_card_le rq (by omega)
      rcases shape with ⟨_,h⟩|⟨_,h⟩
      · exact rn (requal.symm ▸ h)
      · exact h (requal ▸ sh.mpr ⟨rc,e,m,re⟩)
    have vv : r ⊆ V {e} := by rwa [singleV]
    have i := card_le_card (subset_inter rv vv)
    have l := singleton_subset_iff.mpr he
    have e1 := card_singleton e
    have m := (glue a sub l t (singleT (a.1 _ he)) ds (by omega) (by omega)).1
    exact ⟨union_subset sub l,m,by rw [card_union_of_disjoint ds]; omega,
      subset_union_left,disjoint_union_left.mpr ⟨d,by simpa using n⟩⟩
  obtain ⟨h,ft,fc,s,ds⟩ := data
  have l := subset_inter (v.trans (monoV s)) z
  have i := card_le_card l
  obtain ⟨full,_,e⟩ := glue a h u ft w ds (by omega) (by omega)
  have j := eq_of_subset_of_card_le l (by omega)
  exact ⟨u,ds,w,c,by rw [inter_comm,j],v,by rw [card_sdiff,e,w.2]; omega,shape,full⟩

theorem lemma53 (a : Adm k G) (hk : 8 ≤ k) (l : Link G B D X Y p)
    (r : (allPairs G).Reachable (.inl B) (.inl E)) (eb : E ≠ B) (ed : E ≠ D)
    (init : Initial G (X ∪ Y) F) :
    ∃ W q, Attached G (X ∪ Y) F W q ∧
      (q ∈ shadow (X ∪ Y) ∨ (q = p ∧ X.card = 2 ∧ p ∉ shadow G)) := by
  obtain ⟨sub,t,b⟩ := kernel a hk l
  obtain ⟨W,q,u,d,w,c,v,z,m⟩ := raw a hk l r eb ed
  refine ⟨W,q,lift a hk sub t b init u d w c v z ?_,?_⟩
  · exact m.imp_right (fun h => ⟨h.1,h.2.1⟩)
  · exact m.elim (fun h => .inl h.2) (fun h => h.2.2)

#print axioms leave
#print axioms kernel
#print axioms lift
#print axioms lemma53
end BES.Reserve
end
