module
public import Theorem62
@[expose] public section
namespace BES.Seven
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k : ℕ}

structure Clean (G : Fam α) : Prop where
  a : Adm 12 G
  ban : ∀ T ⊆ G, Tight T → T.card ≠ 4 ∧ T.card ≠ 6

structure Box (G S : Fam α) (i : ℕ) : Prop where
  sub : S ⊆ G
  t : Tight S
  c : S.card = i

lemma Box.wit (b : Box G S i) (h : p ∈ allP S) : Witness G p i :=
  ⟨(mem_powersetCard.mp h).2,S,b.sub,b.t,b.c,(mem_powersetCard.mp h).1⟩
lemma getBox (w : Witness G p i) : ∃ S, Box G S i ∧ p ∈ allP S := by
  obtain ⟨c,S,h,t,e,s⟩ := w
  exact ⟨S,⟨h,t,e⟩,mem_powersetCard.mpr ⟨s,c⟩⟩
lemma Box.count (b : Box G S i) : (allP S).card = (i+2).choose 2 := by
  rw [allP,card_powersetCard,b.t.2,b.c]
lemma Box.add (a : Adm 12 G) (b : Box G S i) (d : Box G T j)
    (dis : Disjoint S T) (l : i+j ≤ 12) (x : p ∈ allP S) (y : p ∈ allP T) :
    Box G (S ∪ T) (i+j) ∧ i+j < 12 ∧ V S ∩ V T = p := by
  obtain ⟨u,c⟩ := mem_powersetCard.mp x
  have v := subset_inter u (mem_powersetCard.mp y).1
  have := card_le_card v
  rw [← b.c,← d.c] at l ⊢
  obtain ⟨t,m,n⟩ := glue a b.sub d.sub b.t d.t dis l (by omega)
  exact ⟨⟨union_subset b.sub d.sub,t,card_union_of_disjoint dis⟩,m,
    (eq_of_subset_of_card_le v (by omega)).symm⟩
lemma Box.forbid (a : Adm 12 G) (b : Box G S i) (d : Box G T j)
    (dis : Disjoint S T) (l : i+j = 12) (x : p ∈ allP S) (y : p ∈ allP T) : False :=
  l.not_lt (Box.add a b d dis l.le x y).2.1
lemma Box.only (a : Adm 12 G) (b : Box G S i) (d : Box G T j)
    (dis : Disjoint S T) (l : i+j ≤ 12) (x : p ∈ allP S) (y : p ∈ allP T)
    (u : q ∈ allP S) (v : q ∈ allP T) : p = q := by
  have e := (Box.add a b d dis l x y).2.2
  have f := (Box.add a b d dis l u v).2.2
  exact e.symm.trans f
lemma Box.over (a : Adm 12 G) (b : Box G S i) (d : Box G T j)
    (l : i+j ≤ 12) (nd : ¬ Disjoint S T) :
    Tight (S ∩ T) ∧ Tight (S ∪ T) ∧ V (S ∩ T) = V S ∩ V T ∧ (S ∪ T).card < 12 :=
  uncross a b.sub d.sub b.t d.t (not_disjoint_iff_nonempty_inter.mp nd)
    ((card_union_le _ _).trans (by rw [b.c,d.c];exact l))

def locks (S : Fam α) := (allP S).filter fun p => Forces S p S
lemma lock (u : p ∈ locks S) : p ∈ allP S := (mem_filter.mp u).1
lemma forced (a : Adm 12 G) (b : Box G S i) (d : Box G T j)
    (x : p ∈ locks S) (y : p ∈ allP T) (l : i+j ≤ 12) (nd : ¬ Disjoint S T) : S ⊆ T := by
  obtain ⟨t,_,e,_⟩ := Box.over a b d l nd
  have u : p ⊆ V (S ∩ T) := by rw [e]; exact subset_inter (mem_powersetCard.mp (lock x)).1 (mem_powersetCard.mp y).1
  exact ((mem_filter.mp x).2 (S ∩ T) inter_subset_left t u).trans inter_subset_right

lemma sameLock (a : Clean G) (b : Box G S i) (d : Box G T i)
    (x : p ∈ locks S) (y : p ∈ allP T) (l : i = 2 ∨ i = 3) : S = T := by
  by_cases dis : Disjoint S T
  · have u := (Box.add a.a b d dis (by omega) (lock x) y).1
    obtain ⟨m,n⟩ := a.ban _ u.sub u.t
    have := u.c
    omega
  exact eq_of_subset_of_card_le (forced a.a b d x y (by omega) dis) (by rw [b.c,d.c])

def Ext (G S : Fam α) (j : ℕ) := ∃ T, Box G T j ∧ S ⊆ T
def Safe (G S : Fam α) (p : Finset α) := ∃ T, Box G T 7 ∧ S ⊆ T ∧ p ∉ allP (T \ S)
def Long (G : Fam α) (p : Finset α) := ∃ S, Box G S 5 ∧ p ∈ locks S ∧ Safe G S p
lemma sameFive (a : Adm 12 G) (b : Box G S 5) (d : Box G T 5)
    (x : p ∈ locks S) (y : p ∈ allP T) (e : Safe G S p) : S = T := by
  by_cases dis : Disjoint S T
  · obtain ⟨J,w,h,o⟩ := e
    by_cases g : Disjoint T J
    · exact (Box.forbid a d w g rfl y (allMono h (lock x))).elim
    obtain ⟨_,_,eq,_⟩ := Box.over a d w (by decide) g
    have m : T ∩ J ⊆ J \ S := fun e he => mem_sdiff.mpr ⟨(mem_inter.mp he).2,disjoint_left.mp dis.symm (mem_inter.mp he).1⟩
    apply False.elim ∘ o
    apply allMono m
    apply mem_powersetCard.mpr
    rw [eq]
    exact ⟨subset_inter (mem_powersetCard.mp y).1 (mem_powersetCard.mp (allMono h (lock x))).1,(mem_powersetCard.mp y).2⟩
  exact eq_of_subset_of_card_le (forced a b d x y (by decide) dis) (by rw [b.c,d.c])

lemma longBan (a : Clean G) (l : Long G p) (b : Box G T i)
    (y : p ∈ allP T) (hi : i < 5) (e : Ext G T 5) : False := by
  obtain ⟨S,s,x,f⟩ := l
  obtain ⟨J,d,h⟩ := e
  have eq := sameFive a.a s d x (allMono h y) f
  subst J
  have := card_le_card ((mem_filter.mp x).2 T h b.t (mem_powersetCard.mp y).1)
  rw [s.c,b.c] at this
  omega

lemma shOne (a : Adm 12 G) : p ∈ shadow G ↔ Witness G p 1 := by
  constructor
  · intro h
    obtain ⟨c,e,u,v⟩ := sh.mp h
    exact ⟨c,{e},singleton_subset_iff.mpr u,singleT (a.1 _ u),card_singleton _,by rwa [singleV]⟩
  rintro ⟨c,A,h,_,n,s⟩
  obtain ⟨e,rfl⟩ := card_eq_one.mp n
  rw [singleV] at s
  exact sh.mpr ⟨c,e,singleton_subset_iff.mp h,s⟩

lemma freeShadow (a : Clean G) (b : Box G S i) (x : p ∈ locks S) (h : i = 3 ∨ i = 5) :
    p ∉ shadow G := by
  intro r
  obtain ⟨T,d,y⟩ := getBox ((shOne a.a).mp r)
  by_cases dis : Disjoint S T
  · have u := (Box.add a.a b d dis (by omega) (lock x) y).1
    obtain ⟨m,n⟩ := a.ban _ u.sub u.t
    have := u.c
    omega
  have := card_le_card (forced a.a b d x y (by omega) dis)
  rw [b.c,d.c] at this
  omega

lemma notNearLock (_a : Adm 12 G) (b : Box G S 3) (h : p ∈ allP S) (n : p ∉ near S) :
    p ∈ locks S := by
  refine mem_filter.mpr ⟨h,?_⟩
  intro A s t v
  by_contra bad
  have := card_lt_card (show A ⊂ S from ⟨s,bad⟩)
  have := b.c
  have := card_pos.mpr t.1
  have w : Witness S p A.card := ⟨(mem_powersetCard.mp h).2,A,s,t,rfl,v⟩
  apply n
  rw [nr]
  rcases (show A.card = 1 ∨ A.card = 2 by omega) with e|e
  · exact .inl (e ▸ w)
  · exact .inr (e ▸ w)

end
end BES.Seven
end
