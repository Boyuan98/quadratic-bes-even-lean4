module
public import SevenSum
@[expose] public section
namespace BES.Eight
open Seven Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k : ℕ}

variable {I C E : Finset (Fam α)}

structure Strip (G M : Fam α) (C : Finset (Fam α)) (i : ℕ) : Prop where
  sub : M ⊆ G
  block : ∀ B ∈ C, Box G B i
  sep : ∀ B ∈ C, Disjoint B M
  pw : (C : Set (Fam α)).PairwiseDisjoint id
  count : G.card = M.card + i*C.card
  stop : ∀ T ⊆ M, Tight T → T.card ≠ i

lemma strip (G : Fam α) (i : ℕ) : ∃ M C, Strip G M C i := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases h : ∃ T, Box G T i
    · obtain ⟨T,t⟩ := h
      have lt : G \ T ⊂ G := sdiff_ssubset t.sub t.t.1
      obtain ⟨M,C,v⟩ := ih _ lt
      have dis : ∀ S ⊆ G \ T, Disjoint T S :=
        fun _ u => disjoint_left.mpr fun _ x y => (mem_sdiff.mp (u y)).2 x
      have d : ∀ S ∈ C, Disjoint T S := fun S x => dis _ (v.block S x).sub
      have n : T ∉ C := by
        intro x
        obtain ⟨e,m⟩ := t.t.1
        exact disjoint_left.mp (d T x) m m
      refine ⟨M,insert T C,v.sub.trans sdiff_subset,?_,?_,?_,?_,v.stop⟩
      · intro S x
        rcases mem_insert.mp x with rfl|y
        · exact t
        have s := v.block S y
        exact ⟨s.sub.trans sdiff_subset,s.t,s.c⟩
      · intro S x
        rcases mem_insert.mp x with rfl|y
        · exact dis _ v.sub
        exact v.sep S y
      · intro S x J y ne
        rcases mem_insert.mp x with rfl|hx
        · exact d _ ((mem_insert.mp y).resolve_left (Ne.symm ne))
        rcases mem_insert.mp y with rfl|hy
        · exact (d _ hx).symm
        exact v.pw hx hy ne
      rw [card_insert_of_notMem n,mul_add,mul_one]
      have e := v.count
      rw [card_sdiff_of_subset t.sub,t.c] at e
      have := card_le_card t.sub
      rw [t.c] at this
      omega
    exact ⟨G,∅,Subset.rfl,by simp,by simp,by simp,by simp,fun T u t c => h ⟨T,u,t,c⟩⟩

structure Frame (G M L : Fam α) (C E : Finset (Fam α)) : Prop where
  a : Adm 12 G
  six : Strip G M E 6
  four : Strip M L C 4
variable {f : Frame G M L C E}
lemma Frame.clean (f : Frame G M L C E) : Clean L :=
  ⟨restricted f.a (f.four.sub.trans f.six.sub),fun _ s t =>
    ⟨f.four.stop _ s t,f.six.stop _ (s.trans f.four.sub) t⟩⟩
lemma liftBox (b : Box G S i) (h : G ⊆ H) : Box H S i := ⟨b.sub.trans h,b.t,b.c⟩
lemma Frame.aa (f : Frame G M L C E) (x : A ∈ C) : Box G A 4 :=
  liftBox (f.four.block _ x) f.six.sub
lemma Frame.ll (f : Frame G M L C E) : L ⊆ G := f.four.sub.trans f.six.sub
lemma Frame.ab (f : Frame G M L C E) (x : A ∈ C) (y : B ∈ E) : Disjoint A B :=
  Disjoint.mono_left (f.four.block A x).sub (f.six.sep _ y).symm
lemma Frame.al (f : Frame G M L C E) (x : A ∈ C) (u : T ⊆ L) : Disjoint A T :=
  Disjoint.mono_right u (f.four.sep _ x)
lemma Frame.bl (f : Frame G M L C E) (y : B ∈ E) (u : T ⊆ L) : Disjoint B T :=
  Disjoint.mono_right (u.trans f.four.sub) (f.six.sep _ y)

def inside (C : Finset (Fam α)) (p : Finset α) := ∃ A ∈ C, p ∈ allP A
def fast (C : Finset (Fam α)) (p : Finset α) := ∃ A ∈ C, p ∈ near A
def meet (B : Fam α) (C : Finset (Fam α)) := (allP B).filter (inside C)
lemma fastIn (x : fast C p) : inside C p := by
  obtain ⟨A,h,m⟩ := x
  exact ⟨A,h,mem_powersetCard.mpr (nv m)⟩

lemma bUnique (f : Frame G M L C E) (x : B ∈ E) (y : D ∈ E)
    (u : p ∈ allP B) (v : p ∈ allP D) : B = D := by
  by_contra n
  exact Box.forbid f.a (f.six.block _ x) (f.six.block _ y) (f.six.pw x y n) rfl u v

lemma mateOne (f : Frame G M L C E) (x : A ∈ C) (y : D ∈ C) (z : X ∈ C)
    (n : A ≠ D) (m : A ≠ X) (u : p ∈ allP A) (v : p ∈ allP D)
    (w : q ∈ allP A) (r : q ∈ allP X) : D = X ∧ p = q := by
  have d : Disjoint A D := f.four.pw x y n
  have e : D = X := by
    by_contra j
    have b := (Box.add f.a (f.aa x) (f.aa y) d (by decide) u v).1
    exact Box.forbid f.a b (f.aa z) (disjoint_union_left.mpr ⟨f.four.pw x z m,f.four.pw y z j⟩)
      rfl (allMono subset_union_left w) r
  subst X
  exact ⟨rfl,Box.only f.a (f.aa x) (f.aa y) d (by decide) u v w r⟩

lemma apartOn (a : Adm 12 G) (b : Box G A i) (s : Box G S j) (t : Box G T k)
    (d : Disjoint A S) (e : Disjoint A T) (l : i+j+k ≤ 12) (n : p ≠ q)
    (u : p ∈ allP A) (v : p ∈ allP S) (w : q ∈ allP A) (z : q ∈ allP T) : Disjoint S T :=
  separate a b.sub s.sub t.sub b.t s.t t.t d e (by rw [b.c,s.c,t.c];exact l)
    (mem_powersetCard.mp u).2 (mem_powersetCard.mp w).2 n (mem_powersetCard.mp v).1
    (mem_powersetCard.mp u).1 (mem_powersetCard.mp z).1 (mem_powersetCard.mp w).1

lemma banTen (a : Adm 12 G) (b : Box G A 10) (s : Box G S 1) (t : Box G T 1)
    (d : Disjoint A S) (e : Disjoint A T) (n : p ≠ q)
    (u : p ∈ allP A) (v : p ∈ allP S) (w : q ∈ allP A) (z : q ∈ allP T) : False :=
  Box.forbid a (Box.add a b s d (by decide) u v).1 t
    (disjoint_union_left.mpr ⟨e,apartOn a b s t d e (by decide) n u v w z⟩)
    rfl (allMono subset_union_left w) z

lemma nearTen (a : Adm 12 G) (b : Box G A 10) (h : T ⊆ G) (d : Disjoint A T)
    (u : p ∈ allP A) (v : p ∈ near T) : Witness T p 1 := by
  rcases nr.mp v with w|w
  · exact w
  obtain ⟨S,s,y⟩ := getBox w
  exact (Box.forbid a b (liftBox s h) (Disjoint.mono_right s.sub d) rfl u y).elim

lemma extra {β : Type} [DecidableEq β] {P : Finset β} (l : 3 ≤ P.card) (p q : β) :
    ∃ r ∈ P, p ≠ r ∧ q ≠ r := by
  obtain ⟨r,h,n⟩ := exists_mem_notMem_of_card_lt_card (show ({p,q} : Finset β).card < P.card by
    have := card_le_two (a:=p) (b:=q);omega)
  simp only [mem_insert,mem_singleton,not_or] at n
  exact ⟨r,h,Ne.symm n.1,Ne.symm n.2⟩

end
end BES.Eight
end
