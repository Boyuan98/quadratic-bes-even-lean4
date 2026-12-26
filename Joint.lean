module
public import ForestB
public import Mathlib.Data.Finset.Prod
@[expose] public section
namespace BES.Growth
open Finset Block Chains Reserve TypeA TypeB Incidence
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}

def Kernel (G K : Fam α) : Prop := ∃ B D X Y p, Link G B D X Y p ∧ K = X ∪ Y
def Sole (G F K : Fam α) : Prop := ∀ H ⊆ F, Kernel G H → H = K

lemma ksize (a : Adm k G) (h : Kernel G K) : K.card = 3 ∨ K.card = 4 := by
  obtain ⟨_,_,_,_,_,l,rfl⟩ := h
  rw [card_union_of_disjoint (Disjoint.mono l.x l.y (apart a l.b l.d l.ne)),l.dy]
  rcases l.kind with e|⟨e,_⟩ <;> omega

lemma noShort (h : Forces F p K) (sz : 3 ≤ K.card) : p ∉ near F := by
  intro m
  rcases nr.mp m with ⟨_,U,u,t,c,v⟩|⟨_,U,u,t,c,v⟩ <;>
    have := card_le_card (h _ u t v) <;> omega

lemma toNear (h : S ⊆ T) (t : Tight S) (c : S.card ≤ 2) (pc : p.card = 2)
    (pin : p ⊆ V S) : p ∈ near T := by
  have z := card_pos.mpr t.1
  rw [nr]
  by_cases e : S.card = 1
  · exact .inl ⟨pc,S,h,t,e,pin⟩
  exact .inr ⟨pc,S,h,t,by omega,pin⟩

structure Joint (G S T : Fam α) (p : Finset α) (k : ℕ) : Prop where
  left : S ⊆ G
  right : T ⊆ G
  s : Tight S
  t : Tight T
  dis : Disjoint S T
  bound : (S ∪ T).card ≤ k
  pc : p.card = 2
  eq : V S ∩ V T = p

lemma joint (a : Adm k G) (s : Tight S) (t : Tight T) (hs : S ⊆ G) (ht : T ⊆ G)
    (d : Disjoint S T) (b : S.card + T.card ≤ k) (pc : p.card = 2)
    (i : p ⊆ V S) (j : p ⊆ V T) : Joint G S T p k := by
  have h := card_le_card (subset_inter i j)
  have e := (glue a hs ht s t d b (by omega)).2.2
  exact ⟨hs,ht,s,t,d,(card_union_le _ _).trans b,pc,
    (eq_of_subset_of_card_le (subset_inter i j) (by omega)).symm⟩

lemma Joint.rev (h : Joint G S T p k) : Joint G T S p k :=
  ⟨h.right,h.left,h.t,h.s,h.dis.symm,by rw [union_comm];exact h.bound,h.pc,
   by rw [inter_comm];exact h.eq⟩

lemma Joint.only (h : Joint G S T p k) (i : q ⊆ V S) (j : q ⊆ V T)
    (c : q.card = 2) : q = p := by
  have m := subset_inter i j
  rw [h.eq] at m
  exact eq_of_subset_of_card_le m (by rw [c,h.pc])

lemma Joint.cut (h : Joint G S T p k) (a : Adm k G) (m : A ⊆ S ∪ T) (t : Tight A)
    (l : ¬ A ⊆ S) (r : ¬ A ⊆ T) :
    Tight (A ∩ S) ∧ p ⊆ V (A ∩ S) ∧ (A ∩ S).card < A.card := by
  obtain ⟨u,_,v,_⟩ := splitTight a h.left h.right h.s h.t h.bound h.eq h.pc m t l r
  exact ⟨u,v,card_lt_card ⟨inter_subset_left,fun b => l (b.trans inter_subset_right)⟩⟩

lemma Joint.short (h : Joint G S T p k) (a : Adm k G) (out : p ∉ shadow S)
    (m : A ⊆ S ∪ T) (t : Tight A) (c : A.card ≤ 2) : A ⊆ S ∨ A ⊆ T := by
  by_contra! bad
  obtain ⟨u,v,b⟩ := h.cut a m t bad.1 bad.2
  have z := card_pos.mpr u.1
  obtain ⟨e,y⟩ := card_eq_one.mp (show (A ∩ S).card = 1 by omega)
  rw [y,singleV] at v
  exact out (sh.mpr ⟨h.pc,e,(mem_inter.mp (y.symm ▸ mem_singleton_self e : e ∈ A ∩ S)).2,v⟩)

lemma Joint.keeps (h : Joint G S T p k) (a : Adm k G) (out : p ∉ shadow S)
    (i : q ⊆ V S) (ne : q ≠ p) (n : q ∉ near S) : q ∉ near (S ∪ T) := by
  intro b
  have f : ∀ U ⊆ S ∪ T, Tight U → U.card ≤ 2 → q ⊆ V U → False := by
    intro U m t c v
    rcases h.short a out m t c with x|x
    · exact n (toNear x t c (nv b).2 v)
    · exact ne (h.only i (v.trans (monoV x)) (nv b).2)
  rcases nr.mp b with ⟨_,U,m,t,c,v⟩|⟨_,U,m,t,c,v⟩ <;> exact f U m t (by omega) v

lemma Joint.sole (h : Joint G S T p k) (a : Adm k G) (out : p ∉ near S)
    (c : T.card ≤ 2) (old : Sole G S K) : Sole G (S ∪ T) K := by
  rintro H m ⟨B,D,X,Y,q,l,rfl⟩
  have sz := l.kind
  have dy := l.dy
  have sh : p ∉ shadow S := fun v => out (shNear (tripleSub a h.left) v)
  have v : Kernel G (X ∪ Y) := ⟨B,D,X,Y,q,l,rfl⟩
  have no : ¬ X ∪ Y ⊆ T := by
    intro ht
    have := card_le_card ht
    have := ksize a v
    omega
  rcases h.short a sh (subset_union_left.trans m) l.tx (by omega) with x|x <;>
    rcases h.short a sh (subset_union_right.trans m) l.ty (by omega) with y|y
  · exact old _ (union_subset x y) v
  · have e := h.only (l.px.trans (monoV x)) (l.py.trans (monoV y)) l.pc
    exact (out (e ▸ toNear x l.tx (by omega) l.pc l.px)).elim
  · have e := h.only (l.py.trans (monoV y)) (l.px.trans (monoV x)) l.pc
    exact (out (e ▸ toNear y l.ty (by omega) l.pc l.py)).elim
  · exact (no (union_subset x y)).elim


lemma Joint.preserve (h : Joint G S T p k) (a : Adm k G)
    (v : q ⊆ V S) (o : ¬ q ⊆ V T) (f : Forces S q K) : Forces (S ∪ T) q K := by
  intro U m t w
  have hit : (U ∩ S).Nonempty := by
    by_contra bad
    have u : U ⊆ T := fun e he => (mem_union.mp (m he)).resolve_left
      (fun y => bad ⟨e,mem_inter.mpr ⟨he,y⟩⟩)
    exact o (w.trans (monoV u))
  obtain ⟨z,_,e,_⟩ := uncross a (m.trans (union_subset h.left h.right)) h.left t h.s hit
    ((card_le_card (union_subset m subset_union_left)).trans h.bound)
  exact (f (U ∩ S) inter_subset_right z (by rw [e]; exact subset_inter w v)).trans inter_subset_left

lemma Joint.mixed (h : Joint G S T p k) (a : Adm k G)
    (f : Forces S p K) (o : ¬ q ⊆ V S) (u : ¬ q ⊆ V T) : Forces (S ∪ T) q K := by
  intro U m t w
  obtain ⟨i,j,_⟩ := h.cut a m t (fun z => o (w.trans (monoV z))) (fun z => u (w.trans (monoV z)))
  exact (f _ inter_subset_right i j).trans inter_subset_left

lemma shortForce (_t : Tight W) (pc : p.card = 2)
    (c : W.card = 1 ∨ (W.card = 2 ∧ p ∉ shadow W)) : Forces W p W := by
  intro U u z v
  by_contra bad
  have l := card_lt_card (show U ⊂ W from ⟨u,bad⟩)
  have y := card_pos.mpr z.1
  rcases c with e|⟨e,n⟩
  · omega
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show U.card = 1 by omega)
  rw [singleV] at v
  exact n (sh.mpr ⟨pc,x,singleton_subset_iff.mp u,v⟩)

lemma freshAll (a : Adm k G) (s : W ⊆ G) (t : Tight W) (h : V F ∩ V W = p)
    (pc : p.card = 2) (c : W.card = 1 ∨ (W.card = 2 ∧ p ∉ shadow W)) :
    ∀ e ∈ W, V W \ V F ⊆ e := by
  intro e m
  have ee := edgeV m
  rcases c with u|⟨u,n⟩
  · have z := eq_of_subset_of_card_le (singleton_subset_iff.mpr m) (by rw [card_singleton,u])
    rw [← z,singleV]; exact sdiff_subset
  have miss : (e ∩ V F).card < 2 := by
    by_contra! l
    have inc : e ∩ V F ⊆ p := by
      rw [← h,inter_comm]; exact inter_subset_inter Subset.rfl ee
    have eq := eq_of_subset_of_card_le inc (by omega)
    exact n (sh.mpr ⟨pc,e,m,by rw [← eq];exact inter_subset_left⟩)
  have eq := eq_of_subset_of_card_le (show e \ V F ⊆ V W \ V F from
    sdiff_subset_sdiff ee Subset.rfl) (by
      rw [card_sdiff,card_sdiff,h,pc,t.2,u,a.1 e (s m),inter_comm (V F) e];omega)
  rw [← eq]; exact sdiff_subset

def Mark (F J K : Fam α) (p : Finset α) := p.card = 2 ∧ p ⊆ V F ∧ Forces J p K
def Many (F J K : Fam α) := ∃ C : Fam α, 4 ≤ C.card ∧ ∀ p ∈ C, Mark F J K p

lemma cross {U Z : Finset α} (i : Disjoint U Z) :
    ∃ C : Fam α, C.card = U.card * Z.card ∧
      ∀ q ∈ C, q.card = 2 ∧ ∃ x ∈ U, ∃ y ∈ Z, q = {x,y} := by
  let f : α × α → Finset α := fun z => {z.1,z.2}
  refine ⟨(U ×ˢ Z).image f,?_,?_⟩
  · rw [← card_product]
    apply card_image_of_injOn
    rintro ⟨x,y⟩ m ⟨x',y'⟩ n e
    obtain ⟨u,v⟩ := mem_product.mp m
    obtain ⟨s,t⟩ := mem_product.mp n
    change ({x,y} : Finset α) = {x',y'} at e
    have xh : x ∈ ({x',y'} : Finset α) := e ▸ mem_insert_self _ _
    have yh : y ∈ ({x',y'} : Finset α) := by rw [← e];simp
    simp only [mem_insert,mem_singleton] at xh yh
    exact Prod.ext (xh.resolve_right (fun z => disjoint_left.mp i (z ▸ u) t))
      (yh.resolve_left (fun z => disjoint_left.mp i s (z ▸ v)))
  · intro q h
    obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp h
    obtain ⟨u,v⟩ := mem_product.mp m
    have n : x ≠ y := fun z => disjoint_left.mp i (z ▸ u) v
    exact ⟨by simp [f,n],x,u,y,v,rfl⟩

lemma Joint.marks (h : Joint G S T p k) (a : Adm k G) (f : Forces S p K)
    (sub : F ⊆ S) (pin : p ⊆ V F) (ft : Tight F) :
    ∃ C : Fam α, C.card = F.card * T.card ∧ ∀ q ∈ C, Mark (F ∪ T) (S ∪ T) K q ∧ ¬ q ⊆ V F ∧ ¬ q ⊆ V T := by
  have pf : V F ∩ V T = p := by
    apply Subset.antisymm
    · exact (inter_subset_inter (monoV sub) Subset.rfl).trans h.eq.subset
    · exact subset_inter pin (h.eq ▸ inter_subset_right : p ⊆ V T)
  have d : Disjoint (V F \ V T) (V T \ V S) :=
    disjoint_left.mpr fun _ x y => (mem_sdiff.mp x).2 (mem_sdiff.mp y).1
  obtain ⟨C,c,v⟩ := cross d
  rw [card_sdiff,card_sdiff,inter_comm (V T) (V F),pf,h.eq,h.pc,ft.2,h.t.2] at c
  simp at c
  refine ⟨C,c,?_⟩
  intro q m
  obtain ⟨pc,x,u,y,w,rfl⟩ := v q m
  obtain ⟨xf,xt⟩ := mem_sdiff.mp u
  obtain ⟨yt,ys⟩ := mem_sdiff.mp w
  have o : ¬ ({x,y} : Finset α) ⊆ V S := fun g => ys (g (by simp))
  have n : ¬ ({x,y} : Finset α) ⊆ V T := fun g => xt (g (by simp))
  exact ⟨⟨pc,insert_subset (monoV subset_union_left xf)
    (singleton_subset_iff.mpr (monoV subset_union_right yt)),h.mixed a f o n⟩,
    (fun g => o (g.trans (monoV sub))),n⟩
end BES.Growth
end
