module
public import EightB
@[expose] public section
namespace BES.Eight
open Seven Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k : ℕ}

variable {I C E : Finset (Fam α)}

def Own (C E : Finset (Fam α)) (p : Finset α) := inside C p ∧ ¬ inside E p
def send (C E : Finset (Fam α)) (p q : Finset α) :=
  if Own C E p then if Own C E q then if fast C p then 0 else 14 else 0
  else 14
def splitPay (C E : Finset (Fam α)) : Pay α := fun K p =>
  if h : ∃ q ∈ locks K, p ≠ q then send C E p h.choose + (14 - send C E h.choose p) else 0
lemma splitEq (C E : Finset (Fam α)) (e : locks K = {p,q}) (n : p ≠ q) :
    splitPay C E K p = send C E p q + (14 - send C E q p) := by
  have h : ∃ r ∈ locks K, p ≠ r := ⟨q,by simp [e],n⟩
  have uniq : ∀ r ∈ locks K, p ≠ r → r = q := by simp [e]
  rw [splitPay,dite_eq_left h,uniq _ h.choose_spec.1 h.choose_spec.2]
theorem fairPay (C E : Finset (Fam α)) : Fair (splitPay C E) := by
  intro K c
  obtain ⟨p,q,n,e⟩ := card_eq_two.mp c
  rw [e,sum_pair n,splitEq C E e n,splitEq C E (e.trans (pair_comm _ _)) n.symm]
  unfold send
  split_ifs <;> omega

def hitB (C E : Finset (Fam α)) (p : Finset α) := inside E p ∧ ¬ fast C p
def full (C E : Finset (Fam α)) (p : Finset α) := hitB C E p ∧ fast E p
def part (C E : Finset (Fam α)) (p : Finset α) := hitB C E p ∧ ¬ fast E p
def single (L : Fam α) (E : Finset (Fam α)) (p : Finset α) := ¬ inside E p ∧ p ∈ shadow L
def active (L : Fam α) (E : Finset (Fam α)) (p : Finset α) :=
  ¬ inside E p ∧ Three L p (mark L p)
def oddEnd (L : Fam α) (C E : Finset (Fam α)) (p : Finset α) :=
  active L E p ∧ ∃ q ∈ locks (mark L p), p ≠ q ∧ fast C q
def mate (C : Finset (Fam α)) (A : Fam α) (p : Finset α) :=
  ∃ D ∈ C, A ≠ D ∧ p ∈ allP D
def remote (G M L : Fam α) := (G \ M) ∪ L
def aCost (L : Fam α) (C E : Finset (Fam α)) (p : Finset α) :=
  if inside E p then if fast C p then 0 else if fast E p then 31 else if Long L p then 12 else 10
  else Seven.score L (splitPay C E) p
def aBill (L : Fam α) (C E : Finset (Fam α)) (A : Fam α) (p : Finset α) :=
  2*aCost L C E p + fee (mate C A p) 31

lemma Frame.rem (f : Frame G M L C E) : remote G M L ⊆ G :=
  union_subset sdiff_subset f.ll
lemma Frame.rA (f : Frame G M L C E) (x : A ∈ C) : Disjoint A (remote G M L) :=
  disjoint_union_right.mpr ⟨Disjoint.mono_left (f.four.block _ x).sub disjoint_sdiff_self_right,f.four.sep _ x⟩
lemma Frame.bR (f : Frame G M L C E) (h : B ∈ E) : B ⊆ remote G M L :=
  fun _ m => mem_union_left _ (mem_sdiff.mpr ⟨(f.six.block B h).sub m,disjoint_left.mp (f.six.sep _ h) m⟩)
lemma remoteFull (f : Frame G M L C E) (m : full C E p) : p ∈ near (remote G M L) := by
  obtain ⟨_,B,h,v⟩ := m
  exact nearMono (f.bR h) v
lemma remoteSingle (f : Frame G M L C E) (m : single L E p) : p ∈ near (remote G M L) :=
  nearMono (show L ⊆ remote G M L from subset_union_right) (shNear f.clean.a.1 m.2)

lemma noTwo (f : Frame G M L C E) (x : A ∈ C) (u : p ∈ allP A) (v : p ∈ near L) :
    p ∈ shadow L := by
  rcases nr.mp v with w|w
  · exact (shOne f.clean.a).mpr w
  obtain ⟨T,t,m⟩ := getBox w
  have b := (Box.add (restricted f.a f.six.sub) (f.four.block _ x) (liftBox t f.four.sub)
    (f.al x t.sub) (by decide) u m).1
  exact (f.six.stop _ b.sub b.t b.c).elim
lemma oneSingle (f : Frame G M L C E) (x : A ∈ C) :
    cnt (allP A) (single L E) ≤ 1 := by
  apply cntOne
  intro p u v q w z n
  obtain ⟨S,s,i⟩ := getBox ((shOne f.clean.a).mp v.2)
  obtain ⟨T,t,j⟩ := getBox ((shOne f.clean.a).mp z.2)
  have d := f.al x s.sub
  have e := f.al x t.sub
  have l := apartOn f.a (f.aa x) (liftBox s f.ll) (liftBox t f.ll) d e (by decide) n u i w j
  have a := restricted f.a f.six.sub
  have b := (Box.add a (f.four.block _ x) (liftBox s f.four.sub) d (by decide) u i).1
  have c := (Box.add a b (liftBox t f.four.sub) (disjoint_union_left.mpr ⟨e,l⟩)
    (by decide) (allMono subset_union_left w) j).1
  exact f.six.stop _ c.sub c.t c.c

lemma oneMate (f : Frame G M L C E) (x : A ∈ C) :
    cnt (allP A) (mate C A) ≤ 1 := by
  apply cntOne
  rintro p u ⟨D,y,n,i⟩ q v ⟨X,z,m,j⟩ ne
  exact ne (mateOne f x y z n m u i v j).2

lemma noLong (f : Frame G M L C E) (x : A ∈ C) (u : p ∈ allP A) (v : active L E p)
    (w : q ∈ allP A) (z : Long L q) : False := by
  obtain ⟨_,s,g⟩ := v
  obtain ⟨T,t,j,_⟩ := z
  have d := f.al x s.sub
  have e := f.al x t.sub
  have l : Disjoint (mark L p) T := by
    by_cases n : p = q
    · subst q
      by_contra bad
      have := card_le_card (forced f.clean.a t s j (lock g) (by decide) (fun d => bad d.symm))
      rw [t.c,s.c] at this
      omega
    exact apartOn f.a (f.aa x) (liftBox s f.ll) (liftBox t f.ll) d e (by decide) n u (lock g) w (lock j)
  exact Box.forbid f.a (Box.add f.a (f.aa x) (liftBox s f.ll) d (by decide) u (lock g)).1
    (liftBox t f.ll) (disjoint_union_left.mpr ⟨e,l⟩) rfl (allMono subset_union_left w) (lock j)

lemma noExtend (f : Frame G M L C E) (x : A ∈ C) (u : p ∈ allP A) (v : active L E p)
    (w : q ∈ allP A) (z : active L E q) (n : p ≠ q) : ¬ Ext L (mark L p) 5 := by
  rintro ⟨S,s,h⟩
  obtain ⟨_,t,j⟩ := z
  have d := f.al x s.sub
  have e := f.al x t.sub
  have g := allMono h (lock v.2.2)
  have l := apartOn f.a (f.aa x) (liftBox s f.ll) (liftBox t f.ll) d e (by decide) n u g w (lock j)
  exact Box.forbid f.a (Box.add f.a (f.aa x) (liftBox s f.ll) d (by decide) u g).1
    (liftBox t f.ll) (disjoint_union_left.mpr ⟨e,l⟩) rfl (allMono subset_union_left w) (lock j)

end
end BES.Eight
end
