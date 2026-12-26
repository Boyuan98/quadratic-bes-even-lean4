module
public import EightFrame
@[expose] public section
namespace BES.Eight
open Seven Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k : ℕ}

variable {I C E : Finset (Fam α)}

variable {f : Frame G M L C E}
def cnt (P : Fam α) (u : Finset α → Prop) := (P.filter u).card
def fee (z : Prop) (j : ℕ) := if z then j else 0
omit [DecidableEq α] in
lemma sumFee (P : Fam α) (u : Finset α → Prop) (n : ℕ) :
    (∑ p ∈ P, fee (u p) n) = n * cnt P u := by
  unfold fee cnt
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
omit [DecidableEq α] in
lemma cntMono {u v : Finset α → Prop} (h : ∀ p ∈ P, u p → v p) : cnt P u ≤ cnt P v :=
  card_le_card (by intro p m;obtain ⟨x,y⟩ := mem_filter.mp m;exact mem_filter.mpr ⟨x,h p x y⟩)
omit [DecidableEq α] in
lemma cntOne {u : Finset α → Prop} (h : ∀ p ∈ P, u p → ∀ q ∈ P, u q → p ≠ q → False) :
    cnt P u ≤ 1 := by
  apply card_le_one.mpr
  intro p x q y
  exact by_contra (h p (mem_filter.mp x).1 (mem_filter.mp x).2 q (mem_filter.mp y).1 (mem_filter.mp y).2)
omit [DecidableEq α] in
lemma cntPos {u : Finset α → Prop} (h : 0 < cnt P u) : ∃ p ∈ P, u p := by
  obtain ⟨p,m⟩ := card_pos.mp h
  exact ⟨p,mem_filter.mp m⟩

lemma atTen (a : Adm 12 G) (b : Box G A 10) (h : T ⊆ G) (d : Disjoint A T)
    (u : p ∈ allP A) (v : p ∈ near T) (w : q ∈ allP A) (z : q ∈ near T) (n : p ≠ q) : False := by
  obtain ⟨S,s,x⟩ := getBox (nearTen a b h d u v)
  obtain ⟨J,t,y⟩ := getBox (nearTen a b h d w z)
  exact banTen a b (liftBox s h) (liftBox t h) (Disjoint.mono_right s.sub d)
    (Disjoint.mono_right t.sub d) n u x w y

lemma shortAt (a : Adm 12 G) (b : Box G A i) (s : Box G S j)
    (d : Disjoint A S) (e : i+j = 10) (x : r ∈ allP A) (y : r ∈ allP S)
    (h : T ⊆ G) (t : Disjoint A T) (u : p ∈ allP A) (v : p ∈ near T)
    (diff : r ≠ p ∨ Disjoint S T) :
    ∃ W, Box G W 1 ∧ W ⊆ T ∧ Disjoint (A ∪ S) W ∧ p ∈ allP W := by
  have m := (Box.add a b s d (by omega) x y).1
  rw [e] at m
  have aux : ∀ {W l}, Box T W l → p ∈ allP W → l ≤ 2 → Disjoint (A ∪ S) W := by
    intro W l w z hl
    have k := Disjoint.mono_right w.sub t
    apply disjoint_union_left.mpr
    refine ⟨k,?_⟩
    rcases diff with n|g
    · exact apartOn a b s (liftBox w h) d k (by omega) n x y u z
    exact Disjoint.mono_right w.sub g
  rcases nr.mp v with w|w
  · obtain ⟨W,z,g⟩ := getBox w
    exact ⟨W,liftBox z h,z.sub,aux z g (by decide),g⟩
  obtain ⟨W,z,g⟩ := getBox w
  exact (Box.forbid a m (liftBox z h) (aux z g le_rfl) rfl (allMono subset_union_left u) g).elim

def Contacts (G A : Fam α) (P : Fam α) (j : ℕ) :=
  ∀ p ∈ P, p ∈ allP A ∧ ∃ S, Box G S j ∧ Disjoint A S ∧ p ∈ allP S

lemma threeContact (a : Adm 12 G) (b : Box G A i) (c : Contacts G A P j)
    (e : i+j = 10) (h : T ⊆ G) (t : Disjoint A T) (l : 3 ≤ P.card) :
    cnt (allP A) (· ∈ near T) ≤ 1 := by
  apply cntOne
  intro p u v q w z n
  obtain ⟨r,m,d,g⟩ := extra l p q
  obtain ⟨x,S,s,k,y⟩ := c r m
  obtain ⟨W,o,_,f,i⟩ := shortAt a b s k e x y h t u v (.inl d.symm)
  obtain ⟨J,j,_,u',v'⟩ := shortAt a b s k e x y h t w z (.inl g.symm)
  have r := (Box.add a b s k (by omega) x y).1
  rw [e] at r
  exact banTen a r o j f u' n (allMono subset_union_left u) i (allMono subset_union_left w) v'

lemma bContact (f : Frame G M L C E) (h : B ∈ E) : Contacts G B (meet B C) 4 := by
  intro p m
  obtain ⟨u,A,x,y⟩ := mem_filter.mp m
  exact ⟨u,A,f.aa x,(f.ab x h).symm,y⟩

lemma bShort (f : Frame G M L C E) (h : B ∈ E) (l : 1 ≤ (meet B C).card) :
    cnt (allP B) (· ∈ near L) ≤ 1 := by
  obtain ⟨p,m⟩ := card_pos.mp l
  obtain ⟨x,A,w,y⟩ := mem_filter.mp m
  have b := (Box.add f.a (f.six.block _ h) (f.aa w) (f.ab w h).symm (by decide) x y).1
  apply cntOne
  intro q u v r z o
  exact atTen f.a b f.ll (disjoint_union_left.mpr ⟨f.bl h Subset.rfl,f.al w Subset.rfl⟩)
    (allMono subset_union_left u) v (allMono subset_union_left z) o

lemma bHit (f : Frame G M L C E) (h : B ∈ E) {j r : ℕ} (l : j < 6) (e : r*j = 6) :
    cnt (allP B) (fun p => Witness L p j) < r := by
  have b := f.six.block _ h
  have o : External.Outside 12 6 G B L := by
    refine ⟨f.a,b.sub,f.ll,b.t,f.bl h Subset.rfl,by rw [b.c],?_⟩
    intro T s z
    have d := card_union_of_disjoint (f.bl h s)
    have ne := b.t.1.mono (show B ⊆ B ∪ T from subset_union_left)
    have v := card_sdiff_add_card_inter (V T) (V B)
    have u := counts B T
    rw [inter_comm] at v
    have m := b.c
    have n := b.t.2
    have := (f.a.2 _ (union_subset b.sub (s.trans f.ll)) ne (by omega)).2 (by omega)
    omega
  exact External.hitBound o l e

lemma bLong (f : Frame G M L C E) (h : B ∈ E) (l : 3 ≤ (meet B C).card)
    (u : p ∈ allP B) (v : p ∈ near M) (w : q ∈ allP B) (z : Long L q) : False := by
  obtain ⟨r,m,d,_⟩ := extra l p p
  obtain ⟨x,A,k,y⟩ := mem_filter.mp m
  have b := f.six.block _ h
  obtain ⟨W,t,_,dis,wp⟩ := shortAt f.a b (f.aa k) (f.ab k h).symm rfl x y
    f.six.sub (f.six.sep _ h) u v (.inl d.symm)
  obtain ⟨S,s,g,_⟩ := z
  have i := (disjoint_union_left.mp dis).1
  have j := f.bl h s.sub
  have a := liftBox s f.ll
  have sep : Disjoint W S := by
    by_cases n : p = q
    · subst q
      by_contra bad
      have := card_le_card (forced f.a a t g wp (by decide) (fun d => bad d.symm))
      rw [a.c,t.c] at this
      omega
    exact apartOn f.a b t a i j (by decide) n u wp w (lock g)
  exact Box.forbid f.a (Box.add f.a b t i (by decide) u wp).1 a
    (disjoint_union_left.mpr ⟨j,sep⟩) rfl (allMono subset_union_left w) (lock g)

end
end BES.Eight
end
