module
public import TenPath

/- A separate check for Section 10. Enumerate the principal ideals of each
   level in a list. Only vertices already assigned may be used in a query.
   The image function has arbitrary values away from these vertices.
   Each successful query immediately assigns its two new vertices.
   The stop test is performed only after the whole list. -/
@[expose] public section
namespace BES.Order10
open Finset BES.Tree Seven Ten TypeA
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {L R D : Fam α} {m n j : ℕ} {I J : Shape} {x : Node}

/-- A choice of the order for mapping the two new vertices at a node to
    a given pair. Only two-element targets will be used. -/
structure Order (α : Type) [DecidableEq α] where
  put : Node → Finset α → ℕ → α
  sends : ∀ x p, p.card = 2 → (born x).image (put x p) = p

theorem orderExists (a : Nonempty α) : Nonempty (Order α) := by
  have ok (x : Node) (p : Finset α) :
      ∃ f : ℕ → α, p.card = 2 → (born x).image f = p := by
    by_cases h : p.card = 2
    · obtain ⟨f,e⟩ := mapPair (bornTwo x) h
      exact ⟨f,fun _ => e⟩
    exact ⟨fun _ => a.some,fun t => (h t).elim⟩
  exact ⟨⟨fun x p => (ok x p).choose,fun x p => (ok x p).choose_spec⟩⟩

def other (L : Fam α) (p : Finset α) := V (takeD L p) \ p

def write (L : Fam α) (o : Order α) (x : Node) (f : ℕ → α) (i : ℕ) :=
  if i ∈ born x then o.put x (other L (x.image f)) i else f i

def agrees (o : Order α) (f : ℕ → α) (L : Fam α) (x : Node) :=
  Can L (x.image f) → ∀ i ∈ born x, f i = o.put x (other L (x.image f)) i

variable {o : Order α} {t : Model m L}

private theorem fillAll (L : Fam α) (o : Order α) (w : Good I) (r : ℕ → α) :
    ∃ f : ℕ → α, (∀ i ∈ base, f i = r i) ∧ ∀ x ∈ I, agrees o f L x := by
  induction w with
  | nil => exact ⟨r,fun _ _ => rfl,by simp⟩
  | @step J y w k ih =>
    obtain ⟨f,old,v⟩ := ih
    have fixed (i : ℕ) (h : i ∈ pts J) : write L o y f i = f i :=
      ite_eq_right (fun z => disjoint_left.mp (kidsDis (legalInfo k).2.2) z h)
    have eq (q : Node) (h : q ⊆ pts J) : q.image (write L o y f) = q.image f :=
      image_congr fun i u => fixed i (h u)
    refine ⟨write L o y f, fun i h =>
      (fixed i (mem_union_left _ h)).trans (old i h), ?_⟩
    intro x u
    rcases mem_insert.mp u with rfl|h
    · unfold agrees
      rw [eq _ (legalInfo k).1]
      exact fun _ _ z => ite_eq_left z
    unfold agrees
    rw [eq _ (w.info h).1]
    exact fun c i z => (fixed i (bornSub h z)).trans (v x h c i z)

def follows (t : Model m L) (o : Order α) :=
  ∀ x ∈ (forest (3*m)).biUnion id, agrees o t.f L x

/-- Every ordering choice is represented by a compatible model. Only the
    root images and its attachment are fixed before the first step. -/
theorem completion (a : Clean L) (o : Order α) (m : ℕ) (r : ℕ → α)
    (l : First L R D) (b : base.image r = V R) (u : seed.image r ∈ gaps D) :
    ∃ t : Model m L, t.R = R ∧ t.D = D ∧ (∀ i ∈ base, t.f i = r i) ∧ follows t o := by
  have g : Good ((forest (3*m)).biUnion id) :=
    big (P:=forest (3*m)) (f:=id) fun _ i => (fstMem.mp i).1.1
  obtain ⟨f,e,w⟩ := fillAll L o g r
  have fits (x : Node) (h : x ∈ (forest (3*m)).biUnion id) : Fits L f x := by
    intro c
    obtain ⟨d,k⟩ := takeSpec c
    obtain ⟨s,z⟩ := mem_powersetCard.mp (mem_sdiff.mp k).1
    have q := diaBox a d
    have y : (other L (x.image f)).card = 2 := by
      rw [other,card_sdiff_of_subset s,z,q.t.2,q.c]
    have ex : (born x).image f = other L (x.image f) :=
      (image_congr (w x h c)).trans (o.sends _ _ y)
    rw [room,image_union,ex,other,union_sdiff_of_subset s]
  have b' : base.image f = V R := (image_congr e).trans b
  have z : seed.image f = seed.image r :=
    image_congr fun i h => e i ((by decide : seed ⊆ base) h)
  exact ⟨⟨R,D,f,l,b',by rwa [z],fits⟩,rfl,rfl,e,w⟩


/-- The register for one primary. Only the new vertices of filled
    diamonds and the three original vertices have assigned images. -/
structure Register (α : Type) where
  done : Shape
  asked : Finset Shape
  missed : Finset Shape
  f : ℕ → α

def visit (L : Fam α) (o : Order α) (s : Register α) (I : Shape) : Register α :=
  if prev I ⊆ s.done then
    if Can L ((key I).image s.f) then
      ⟨insert (key I) s.done,insert I s.asked,s.missed,write L o (key I) s.f⟩
    else ⟨s.done,insert I s.asked,insert I s.missed,s.f⟩
  else s

def clear (s : Register α) : Register α := ⟨s.done,∅,∅,s.f⟩

def fixedOn (t : Model m L) (s : Register α) :=
  ∀ i ∈ pts s.done, s.f i = t.f i

/-- After any prefix A of the current list, the recorded sets are the
    restrictions of the corresponding level sets. -/
structure Prefix (t : Model m L) (n : ℕ) (A : Finset Shape) (s : Register α) : Prop where
  done : s.done = Tree.pack t.ok n ∪ (A ∩ success t.ok (n+1)).image key
  asked : s.asked = A ∩ query t.ok (n+1)
  missed : s.missed = A ∩ miss t.ok (n+1)
  coord : fixedOn t s

variable {s : Register α} {A : Finset Shape}

theorem Prefix.bounds (z : Prefix t n A s) :
    Tree.pack t.ok n ⊆ s.done ∧ OK t.ok s.done := by
  rw [z.done]
  refine ⟨subset_union_left,?_⟩
  intro x h
  rcases mem_union.mp h with v|v
  · exact packOK _ _ x v
  obtain ⟨J,k,rfl⟩ := mem_image.mp v
  obtain ⟨⟨p,_⟩,w⟩ := succMem.mp (mem_inter.mp k).2
  exact w _ p.mem

/-- Eligibility cannot change during a level, even though the register
    is updated immediately after each successful request. -/
theorem Prefix.eligible (z : Prefix t n A s) (h : I ∈ state ∅ (n+1) 1) :
    prev I ⊆ s.done ↔ I ∈ query t.ok (n+1) := by
  obtain ⟨b,c⟩ := st.mp h
  constructor
  · exact fun p => qry.mpr ⟨⟨b,c⟩,fun x v => z.bounds.2 x (p v)⟩
  intro w
  exact (inPack b.before.1 (qry.mp w).2
    (show (prev I).card ≤ n by have := b.sz;omega)).trans z.bounds.1

theorem Prefix.image (z : Prefix t n A s) (h : I ∈ state ∅ (n+1) 1)
    (v : prev I ⊆ s.done) : (key I).image s.f = t.pair (key I) :=
  image_congr fun i y => z.coord i (ptMono v ((legalInfo (st.mp h).1.before.2).1 y))

private theorem succIff : I ∈ success t.ok j ↔ I ∈ query t.ok j ∧ t.ok (key I) := by
  rw [succMem,qry]
  constructor
  · exact fun ⟨⟨b,c⟩,w⟩ => ⟨⟨⟨b,c⟩,fun p v => w p (mem_erase.mp v).2⟩,w _ b.mem⟩
  rintro ⟨⟨⟨b,c⟩,w⟩,v⟩
  refine ⟨⟨b,c⟩,fun p h => ?_⟩
  by_cases e : p = key I
  · rwa [e]
  exact w p (mem_erase.mpr ⟨e,h⟩)

private theorem hit {B : Finset Shape} (h : I ∈ B) : insert I A ∩ B = insert I (A ∩ B) := by
  ext q
  simp only [mem_inter,mem_insert]
  grind

private theorem skip {B : Finset Shape} (h : I ∉ B) : insert I A ∩ B = A ∩ B := by
  ext q
  simp only [mem_inter,mem_insert]
  grind

theorem Prefix.next (z : Prefix t n A s) (e : follows t o) (l : n+1 ≤ 3*m)
    (h : I ∈ state ∅ (n+1) 1) : Prefix t n (insert I A) (visit L o s I) := by
  have f : I ∈ miss t.ok (n+1) ↔ I ∈ query t.ok (n+1) ∧ ¬t.ok (key I) := mem_filter
  by_cases y : prev I ⊆ s.done
  · have q := (z.eligible h).mp y
    have fp := z.image h y
    rw [visit,ite_eq_left y,fp]
    change Prefix t n _ (if t.ok (key I) then _ else _)
    by_cases c : t.ok (key I)
    · rw [ite_eq_left c]
      have b : I ∉ miss t.ok (n+1) := fun r => (f.mp r).2 c
      refine ⟨?_,?_,?_,?_⟩
      · dsimp only
        rw [z.done,hit (succIff.mpr ⟨q,c⟩),image_insert,union_insert]
      · dsimp only
        rw [z.asked,hit q]
      · dsimp only
        rw [z.missed,skip b]
      change ∀ i ∈ pts (insert (key I) s.done), write L o (key I) s.f i = t.f i
      rw [ptIns]
      intro i hi
      have k : key I ∈ (forest (3*m)).biUnion id := by
        have g := st.mp h
        exact mem_biUnion.mpr ⟨I,fstMem.mpr ⟨g.1,g.2.le.trans l⟩,g.1.mem⟩
      unfold write
      by_cases r : i ∈ born (key I)
      · rw [ite_eq_left r,fp]
        exact (e _ k c i r).symm
      rw [ite_eq_right r]
      exact z.coord _ ((mem_union.mp hi).resolve_right r)
    rw [ite_eq_right c]
    have b : I ∉ success t.ok (n+1) := fun r => c (succIff.mp r).2
    refine ⟨?_,?_,?_,z.coord⟩
    · rw [skip b];exact z.done
    · dsimp only
      rw [z.asked,hit q]
    · dsimp only
      rw [z.missed,hit (f.mpr ⟨q,c⟩)]
  have u : I ∉ query t.ok (n+1) := fun q => y ((z.eligible h).mpr q)
  have v : I ∉ success t.ok (n+1) := fun q => u (succIff.mp q).1
  have b : I ∉ miss t.ok (n+1) := fun q => u (f.mp q).1
  rw [visit,ite_eq_right y]
  refine ⟨?_,?_,?_,z.coord⟩
  · rw [skip v];exact z.done
  · rw [skip u];exact z.asked
  rw [skip b];exact z.missed


def scan (L : Fam α) (o : Order α) (s : Register α) (xs : List Shape) :=
  xs.foldl (visit L o) (clear s)

theorem everyPrefix (e : follows t o) (l : n+1 ≤ 3*m)
    (w : s.done = Tree.pack t.ok n) (k : fixedOn t s) (xs : List Shape)
    (h : xs.toFinset ⊆ state ∅ (n+1) 1) :
    Prefix t n xs.toFinset (scan L o s xs) := by
  induction xs using List.reverseRecOn with
  | nil =>
    refine ⟨?_,?_,?_,k⟩ <;> simp [scan,clear,w]
  | append_singleton ys I ih =>
    simp only [List.toFinset_append,List.toFinset_cons,List.toFinset_nil,union_insert,union_empty] at h ⊢
    have y := ih ((subset_insert _ _).trans h)
    unfold scan
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact y.next e l (h (mem_insert_self _ _))

private theorem packed (d : Node → Prop) (n : ℕ) :
    Tree.pack d (n+1) = Tree.pack d n ∪ (success d (n+1)).image key := by
  ext p
  rw [packMem,mem_union,packMem,mem_image]
  constructor
  · rintro ⟨I,⟨g,l⟩,a,rfl⟩
    rcases Nat.lt_or_eq_of_le l with h|h
    · exact .inl ⟨_,⟨g,by omega⟩,a,rfl⟩
    exact .inr ⟨_,succMem.mpr ⟨⟨g,h⟩,a⟩,rfl⟩
  rintro (⟨I,⟨g,l⟩,a,rfl⟩|⟨I,w,rfl⟩)
  · exact ⟨_,⟨g,by omega⟩,a,rfl⟩
  obtain ⟨⟨g,l⟩,a⟩ := succMem.mp w
  exact ⟨I,⟨g,l.le⟩,a,rfl⟩

/-- An arbitrary listing gives exactly the same three sets at the end
    of the level. The assignments agree on all vertices in use. -/
theorem level (e : follows t o) (l : n+1 ≤ 3*m)
    (w : s.done = Tree.pack t.ok n) (k : fixedOn t s)
    (xs : List Shape) (h : xs.toFinset = state ∅ (n+1) 1) :
    let u := scan L o s xs
    u.done = Tree.pack t.ok (n+1) ∧ u.asked = query t.ok (n+1) ∧
      u.missed = miss t.ok (n+1) ∧ fixedOn t u := by
  have p := everyPrefix e l w k xs h.le
  have b : success t.ok (n+1) ⊆ xs.toFinset := h.symm ▸ filter_subset _ _
  have q : query t.ok (n+1) ⊆ xs.toFinset := h.symm ▸ filter_subset _ _
  have f : miss t.ok (n+1) ⊆ xs.toFinset := (filter_subset _ _).trans q
  refine ⟨?_,?_,?_,p.coord⟩
  · rw [p.done,inter_eq_right.mpr b,packed]
  · rw [p.asked,inter_eq_right.mpr q]
  rw [p.missed,inter_eq_right.mpr f]


/-- One enumeration for each level, including the given first diamond
    at level 1. No particular order within a level is prescribed. -/
structure Schedule where
  row : ℕ → List Shape
  covers : ∀ j, (row j).toFinset = state ∅ j 1
  once : ∀ j, (row j).Nodup

theorem scheduleExists : Nonempty Schedule :=
  ⟨⟨fun j => (state ∅ j 1).toList, fun _ => toList_toFinset _, fun _ => nodup_toList _⟩⟩

structure Trace (α : Type) where
  reg : Register α
  live : Prop

def limit (j : ℕ) := if j ≤ 2 then 1 else if j = 3 then 5 else 50

/-- Work in increasing size. The first level initializes the primary.
    Never reactivate a stopped copy. The counts in the register always
    concern just the last level, even after a stop. -/
def run (L : Fam α) (o : Order α) (r : ℕ → α) (u : Schedule) : ℕ → Trace α
  | 0 => ⟨⟨∅,∅,∅,r⟩,True⟩
  | i+1 =>
    let h := run L o r u i
    if h.live then
      let s := scan L o h.reg (u.row (i+1))
      ⟨s, ¬ (2 ≤ i+1 ∧ limit (i+1) ≤ s.missed.card)⟩
    else ⟨clear h.reg,False⟩

def exactAt (t : Model m L) (j : ℕ) (h : Trace α) :=
    (h.live ↔ runs t.ok (j+1)) ∧
    (runs t.ok j → h.reg.done = Tree.pack t.ok j ∧ fixedOn t h.reg ∧
      (0 < j → h.reg.asked = query t.ok j ∧ h.reg.missed = miss t.ok j)) ∧
    (¬runs t.ok j → h.reg.asked = ∅ ∧ h.reg.missed = ∅)

variable {r : ℕ → α}

private theorem stepRuns {d : Node → Prop} : runs d (j+1) ↔
    runs d j ∧ ¬(2 ≤ j ∧ stop d j) := by
  constructor
  · exact fun h => ⟨h.down (by omega),fun y => h _ y.1 (by omega) y.2⟩
  rintro ⟨g,h⟩ i a w k
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ w) with b|rfl
  · exact g _ a b k
  exact h ⟨a,k⟩

theorem exactRun (e : follows t o) (f : ∀ i ∈ base, t.f i = r i)
    (u : Schedule) (l : j ≤ 3*m) : exactAt t j (run L o r u j) := by
  induction j with
  | zero =>
    have v : runs t.ok 1 := fun i x y => by omega
    have z : runs t.ok 0 := v.down (by omega)
    refine ⟨⟨fun _ => v,fun _ => True.intro⟩,fun _ => ⟨?_,?_,?_⟩,fun w => (w z).elim⟩
    · simp [run,Tree.pack,forest]
    · intro i h
      have h' : i ∈ base := by simpa [run,pts,babies] using h
      exact (f i h').symm
    omega
  | succ j ih =>
    obtain ⟨v,b,_⟩ := ih (by omega)
    rw [run]
    dsimp only
    by_cases h : runs t.ok (j+1)
    · rw [ite_eq_left (v.mpr h)]
      obtain ⟨w,k,_⟩ := b (h.down (by omega))
      obtain ⟨p,q,z,g⟩ := level e l w k _ (u.covers _)
      refine ⟨?_,fun _ => ⟨p,g,fun _ => ⟨q,z⟩⟩,fun w => (w h).elim⟩
      dsimp only
      rw [z,stepRuns,and_iff_right h]
      rfl
    rw [ite_eq_right (fun a => h (v.mp a))]
    exact ⟨⟨False.elim,fun k => (h (k.down (by omega))).elim⟩,
      fun k => (h k).elim,fun _ => ⟨rfl,rfl⟩⟩


/-- The ordinary requests from size 3 through K/2-1 and their status,
    including all requests on the stopping level itself. -/
theorem requests (e : follows t o) (f : ∀ i ∈ base, t.f i = r i)
    (u : Schedule) (a : 2 ≤ j) (l : j ≤ 3*m) (I : Shape) :
    let z := run L o r u j
    (I ∈ z.reg.asked ↔ t.Req I j) ∧
    (I ∈ z.reg.missed ↔ t.Req I j ∧ ¬ t.ok (key I)) ∧
    (z.live ↔ runs t.ok (j+1)) := by
  obtain ⟨v,b,c⟩ := exactRun e f u l
  by_cases y : runs t.ok j
  · obtain ⟨q,h⟩ := (b y).2.2 (by omega)
    dsimp only
    rw [q,h,miss,mem_filter]
    simp [Model.Req,l,y,v]
  dsimp only
  rw [(c y).1,(c y).2]
  simp [Model.Req,y,v]

/-- If a level was reached, all and only the filled nodes up through that
    level have assigned images. Even unfilled requests have the claimed
    image for their attachment pair. -/
theorem actualPairs (e : follows t o) (f : ∀ i ∈ base, t.f i = r i)
    (u : Schedule) (h : t.Req I j) :
    let z := (run L o r u j).reg
    z.done = Tree.pack t.ok j ∧ (key I).image z.f = t.pair (key I) := by
  obtain ⟨v,w,_⟩ := (exactRun e f u h.2.1).2.1 h.2.2
  refine ⟨v,image_congr fun i b => w i ?_⟩
  have p : prev I ⊆ Tree.pack t.ok j :=
    inPack h.key.before.1 (qry.mp h.1).2 (by have := h.num;omega)
  rw [v]
  exact ptMono p ((legalInfo h.key.before.2).1 b)

/-- The same orientation choices and root assignment work for all lists,
    with arbitrary initial values away from the root vertices. -/
theorem orderIndependent (a : Clean L) (o : Order α) (m : ℕ)
    (r : ℕ → α) (l : First L R D) (b : base.image r = V R) (g : seed.image r ∈ gaps D) :
    ∃ t : Model m L, t.R = R ∧ t.D = D ∧ (∀ i ∈ base, t.f i = r i) ∧
      ∀ (u : Schedule) (f : ℕ → α), (∀ i ∈ base, f i = r i) →
      ∀ j, 2 ≤ j → j ≤ 3*m →
      let z := run L o f u j
      (z.live ↔ runs t.ok (j+1)) ∧
      (runs t.ok j → z.reg.done = Tree.pack t.ok j ∧ fixedOn t z.reg) ∧
      ∀ I, (I ∈ z.reg.asked ↔ t.Req I j) ∧
        (I ∈ z.reg.missed ↔ t.Req I j ∧ ¬ t.ok (key I)) ∧
        (t.Req I j → (key I).image z.reg.f = t.pair (key I)) := by
  obtain ⟨t,p,q,y,h⟩ := completion a o m r l b g
  refine ⟨t,p,q,y,?_⟩
  intro u f w j c k
  have e : ∀ i ∈ base, t.f i = f i := fun i s => (y i s).trans (w i s).symm
  have z := exactRun h e u k
  refine ⟨z.1,fun v => ⟨(z.2.1 v).1,(z.2.1 v).2.1⟩,fun I => ?_⟩
  have x := requests h e u c k I
  exact ⟨x.1,x.2.1,fun v => (actualPairs h e u v).2⟩


/-- Conversely, the exact model used by the weight calculation can be
    realized by choosing the orders of its two new vertices. -/
theorem modelOrder (a : Clean L) (t : Model m L) : ∃ o : Order α, follows t o := by
  obtain ⟨v⟩ := orderExists (show Nonempty α from ⟨t.f 0⟩)
  let o : Order α := {
    put := fun x p => if p = (born x).image t.f then t.f else v.put x p
    sends := by
      intro x p h
      split
      · exact Eq.symm (by assumption)
      exact v.sends x p h }
  refine ⟨o,?_⟩
  intro x k h i hi
  obtain ⟨d,y⟩ := takeSpec h
  obtain ⟨s,c⟩ := mem_powersetCard.mp (mem_sdiff.mp y).1
  have b := diaBox a d
  have sz : (other L (x.image t.f)).card = 2 := by
    rw [other,card_sdiff_of_subset s,c,b.t.2,b.c]
  have g := t.fit x k h
  rw [room,image_union] at g
  have sub : other L (x.image t.f) ⊆ (born x).image t.f := by
    unfold other
    rw [← g]
    exact fun u hu => (mem_union.mp (mem_sdiff.mp hu).1).resolve_left (mem_sdiff.mp hu).2
  have eq := eq_of_subset_of_card_le sub
    (card_image_le.trans (le_of_eq ((bornTwo x).trans sz.symm)))
  dsimp only [o]
  rw [ite_eq_left eq]

/-- No choice of model in the counting proof needs a different
    hypothesis. For that very model all listings give the same observations. -/
theorem realizeModel (a : Clean L) (t : Model m L) :
    ∃ o : Order α, ∀ (u : Schedule) (r : ℕ → α), (∀ i ∈ base, t.f i = r i) →
    ∀ j, 2 ≤ j → j ≤ 3*m →
      let z := run L o r u j
      (z.live ↔ runs t.ok (j+1)) ∧
      (runs t.ok j → z.reg.done = Tree.pack t.ok j ∧ fixedOn t z.reg) ∧
      ∀ I, (I ∈ z.reg.asked ↔ t.Req I j) ∧
        (I ∈ z.reg.missed ↔ t.Req I j ∧ ¬ t.ok (key I)) ∧
        (t.Req I j → (key I).image z.reg.f = t.pair (key I)) := by
  obtain ⟨o,h⟩ := modelOrder a t
  refine ⟨o,?_⟩
  intro u r e j c k
  have z := exactRun h e u k
  refine ⟨z.1,fun v => ⟨(z.2.1 v).1,(z.2.1 v).2.1⟩,fun I => ?_⟩
  have x := requests h e u c k I
  exact ⟨x.1,x.2.1,fun v => (actualPairs h e u v).2⟩

section Several
variable {ι : Type} [DecidableEq ι]

/-- Retain only the entries for primary i, in their original order. -/
def project (i : ι) (xs : List (ι × Shape)) :=
  xs.filterMap fun z => if z.1 = i then some z.2 else none

/-- One global step reads and writes just the selected register.
    Inactive primaries can be omitted from the list. -/
def step (L : Fam α) (o : ι → Order α) (s : ι → Register α)
    (z : ι × Shape) (i : ι) :=
  if z.1 = i then visit L (o i) (s i) z.2 else s i

theorem interleaving (L : Fam α) (o : ι → Order α) (s : ι → Register α)
    (xs : List (ι × Shape)) (i : ι) :
    xs.foldl (step L o) s i = (project i xs).foldl (visit L (o i)) (s i) := by
  induction xs generalizing s with
  | nil => rfl
  | cons z xs ih =>
    rw [List.foldl_cons,ih]
    by_cases h : z.1 = i
    · simp [project,h,step]
    simp [project,h,step]

theorem globalLevel (o : ι → Order α) (s : ι → Register α)
    (xs : List (ι × Shape)) (i : ι) (e : follows t (o i)) (l : n+1 ≤ 3*m)
    (w : (s i).done = Tree.pack t.ok n) (k : fixedOn t (s i))
    (h : (project i xs).toFinset = state ∅ (n+1) 1) :
    let z := xs.foldl (step L o) (fun i => clear (s i)) i
    z.done = Tree.pack t.ok (n+1) ∧ z.asked = query t.ok (n+1) ∧
      z.missed = miss t.ok (n+1) ∧ fixedOn t z := by
  rw [interleaving]
  exact level e l w k _ h

end Several


/-- Each candidate is inspected once at its own level. -/
theorem visitsOnce (u : Schedule) (g : main I) :
    (u.row I.card).count I = 1 ∧ ∀ i, i ≠ I.card → I ∉ u.row i := by
  constructor
  · apply List.count_eq_one_of_mem (u.once _)
    rw [← List.mem_toFinset,u.covers,st]
    exact ⟨g,rfl⟩
  intro i h k
  rw [← List.mem_toFinset,u.covers,st] at k
  exact h k.2.symm

/-- For a fresh candidate, writing to its two new positions cannot
    overwrite any image previously assigned. -/
theorem Prefix.fresh (z : Prefix t n A s) (h : I ∈ state ∅ (n+1) 1) (p : I ∉ A) :
    key I ∉ s.done ∧ Disjoint (born (key I)) (pts s.done) := by
  have v : key I ∉ s.done := by
    obtain ⟨g,f⟩ := st.mp h
    rw [z.done]
    intro k
    rcases mem_union.mp k with a|a
    · obtain ⟨J,⟨b,c⟩,_,u⟩ := packMem.mp a
      rw [b.uniq g u,f] at c
      omega
    obtain ⟨J,w,u⟩ := mem_image.mp a
    obtain ⟨q,d⟩ := mem_inter.mp w
    exact p (((succMem.mp d).1.1.uniq g u) ▸ q)
  exact ⟨v,kidsDis v⟩

/-- The root hypotheses of the forward correspondence are available
    for each primary. -/
theorem initialImages (a : Clean L) (h : First L R D) :
    ∃ r : ℕ → α, base.image r = V R ∧ seed.image r ∈ gaps D := by
  obtain ⟨t,u,v⟩ := modelExists a h 1
  exact ⟨t.f,t.baseEq.trans (congrArg V v),u ▸ t.seedGap⟩

/-- Two listings agree on live status, requests and missing sets even
    after stopping. They also agree on the whole filled
    set and on all assigned vertices. -/
theorem compareRuns (a : Clean L) (o : Order α) (m : ℕ)
    (r f : ℕ → α) (l : First L R D) (b : base.image r = V R) (g : seed.image r ∈ gaps D)
    (same : ∀ i ∈ base, r i = f i) (u v : Schedule) (j : ℕ) (c : 2 ≤ j) (k : j ≤ 3*m) :
    let y := run L o r u j
    let z := run L o f v j
    (y.live ↔ z.live) ∧ y.reg.asked = z.reg.asked ∧ y.reg.missed = z.reg.missed ∧
      (y.reg.done = z.reg.done ∧ ∀ i ∈ pts y.reg.done, y.reg.f i = z.reg.f i) := by
  obtain ⟨t,_,_,w,h⟩ := completion a o m r l b g
  have wf : ∀ i ∈ base, t.f i = f i := fun i e => (w i e).trans (same i e)
  have eq : ∀ n, n ≤ 3*m →
      let y := (run L o r u n).reg
      let z := (run L o f v n).reg
      y.done = z.done ∧ ∀ i ∈ pts y.done, y.f i = z.f i := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨rfl,fun i b => same i (by simpa [run,pts,babies] using b)⟩
    | succ n ih =>
      intro d
      by_cases q : runs t.ok (n+1)
      · obtain ⟨a₁,b₁,_⟩ := (exactRun h w u d).2.1 q
        obtain ⟨a₂,b₂,_⟩ := (exactRun h wf v d).2.1 q
        have m' := a₁.trans a₂.symm
        refine ⟨m',fun i x => (b₁ i x).trans (b₂ i ?_).symm⟩
        rw [← m']
        exact x
      have old := ih (by omega)
      have e₁ := (exactRun h w u (show n ≤ 3*m by omega)).1
      have e₂ := (exactRun h wf v (show n ≤ 3*m by omega)).1
      simp only [run,ite_eq_right (mt e₁.mp q),ite_eq_right (mt e₂.mp q)]
      exact old
  dsimp only
  refine ⟨(exactRun h w u k).1.trans (exactRun h wf v k).1.symm,?_,?_,eq j k⟩
  · ext I
    exact (requests h w u c k I).1.trans (requests h wf v c k I).1.symm
  ext I
  exact (requests h w u c k I).2.1.trans (requests h wf v c k I).2.1.symm

end
end BES.Order10
end
