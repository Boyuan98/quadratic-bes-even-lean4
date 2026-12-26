module
public import Lemma82
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
@[expose] public section
open Finset SimpleGraph
namespace BES.Incidence
open Block
variable {α : Type} [DecidableEq α] {G B S T D : Fam α} {p q : Finset α} {k : ℕ}
open scoped Classical

-- A whole shadow component, expressed by closure under one adjacency.
def Closed (G S : Fam α) : Prop :=
  ∀ e ∈ G, (shadow S ∩ shadow {e}).Nonempty → e ∈ S
structure Component (G B : Fam α) : Prop where
  sub : B ⊆ G
  conn : Branch B
  closed : Closed G B

lemma shadowMono (h : S ⊆ T) : shadow S ⊆ shadow T := by
  intro p hp
  obtain ⟨pc,e,he,m⟩ := sh.mp hp
  exact sh.mpr ⟨pc,e,h he,m⟩

-- A connected family which touches a closed set lies wholly inside it.
lemma absorb (cl : Closed G S) (b : Branch B) (h : B ⊆ G)
    (meet : (shadow S ∩ shadow B).Nonempty) : B ⊆ S := by
  induction b with
  | one e => exact singleton_subset_iff.mpr (cl e (singleton_subset_iff.mp h) meet)
  | @add A e br he edge ih =>
    have hg := singleton_subset_iff.mp (subset_union_right.trans h)
    have ag := subset_union_left.trans h
    obtain ⟨p,hp⟩ := edge
    obtain ⟨pa,pe⟩ := mem_inter.mp hp
    obtain ⟨q,hq⟩ := meet
    rw [shadowUnion] at hq
    obtain ⟨qs,qt⟩ := mem_inter.mp hq
    rcases mem_union.mp qt with qa|qe
    · have u := ih ag ⟨q,mem_inter.mpr ⟨qs,qa⟩⟩
      exact union_subset u (singleton_subset_iff.mpr
        (cl e hg ⟨p,mem_inter.mpr ⟨shadowMono u pa,pe⟩⟩))
    · have u := singleton_subset_iff.mpr (cl e hg ⟨q,mem_inter.mpr ⟨qs,qe⟩⟩)
      exact union_subset (ih ag ⟨p,mem_inter.mpr ⟨shadowMono u pe,pa⟩⟩) u

lemma selfMeet (a : Adm k G) (h : S ⊆ G) (n : S.Nonempty) :
    (shadow S).Nonempty := by
  obtain ⟨e,he⟩ := n
  obtain ⟨p,m,c⟩ := exists_subset_card_eq (show 2 ≤ e.card by rw [a.1 _ (h he)]; decide)
  exact ⟨p,sh.mpr ⟨c,e,he,m⟩⟩

lemma splitClosed (a : Adm k G) (cl : Closed G S) (b : Component G B) :
    B ⊆ S ∨ Disjoint S B := by
  by_cases d : Disjoint S B
  · exact .inr d
  obtain ⟨p,hp⟩ := selfMeet a (inter_subset_right.trans b.sub)
    (not_disjoint_iff_nonempty_inter.mp d)
  exact .inl (absorb cl b.conn b.sub ⟨p,mem_inter.mpr
    ⟨shadowMono inter_subset_left hp,shadowMono inter_subset_right hp⟩⟩)

lemma unique (b : Component G B) (d : Component G D)
    (x : p ∈ shadow B) (y : p ∈ shadow D) : B = D :=
  Subset.antisymm (absorb d.closed b.conn b.sub ⟨p,mem_inter.mpr ⟨y,x⟩⟩)
    (absorb b.closed d.conn d.sub ⟨p,mem_inter.mpr ⟨x,y⟩⟩)

lemma branchNE (b : Branch B) : B.Nonempty := by
  induction b with
  | one => simp
  | add _ _ _ ih => exact ih.mono subset_union_left

-- Grow from any connected seed, retaining all of its edges.
theorem grow (a : Adm k G) (b : Component G B) (s : Branch S) (h : S ⊆ B)
    {r : ℕ} (lo : S.card ≤ r) (hi : r ≤ B.card) :
    ∃ R ⊆ B, Branch R ∧ S ⊆ R ∧ R.card = r := by
  induction r,lo using Nat.le_induction with
  | base => exact ⟨S,h,s,Subset.rfl,rfl⟩
  | succ r _ ih =>
    obtain ⟨R,sub,br,seed,c⟩ := ih (by omega)
    have n : ¬ Closed B R := by
      intro cl
      obtain ⟨p,hp⟩ := selfMeet a (sub.trans b.sub) (branchNE br)
      have u := absorb cl b.conn Subset.rfl ⟨p,mem_inter.mpr ⟨hp,shadowMono sub hp⟩⟩
      have := card_le_card u
      omega
    unfold Closed at n
    push Not at n
    obtain ⟨f,hf,m,out⟩ := n
    refine ⟨R ∪ {f},union_subset sub (singleton_subset_iff.mpr hf),.add br out m,
      seed.trans subset_union_left,?_⟩
    rw [card_union_of_disjoint (show Disjoint R {f} by simpa using out),card_singleton,c]

lemma small (a : Adm k G) (b : Component G B) (hk : 2 ≤ k) :
    B.card < k ∧ Tight B := by
  have lt : B.card < k := by
    by_contra! bad
    obtain ⟨e,he⟩ := branchNE b.conn
    obtain ⟨R,h,r,_,c⟩ := grow a b (.one e) (singleton_subset_iff.mpr he)
      (by rw [card_singleton]; omega) bad
    have t := (branchCount a r (h.trans b.sub) (by omega)).1
    have l := (a.2 R (h.trans b.sub) t.1 (by omega)).2 c
    have := t.2
    omega
  exact ⟨lt,(branchCount a b.conn b.sub lt.le).1⟩


-- An incident pair has a connected witness of any allowed size.
lemma choosePart (a : Adm k G) (b : Component G B) (hk : 2 ≤ k)
    (m : p ∈ near B) {r : ℕ} (lo : 1 ≤ r) (hi : r ≤ B.card)
    (ok : 2 ≤ r ∨ p ∈ shadow B) :
    ∃ R ⊆ B, Tight R ∧ p ⊆ V R ∧ R.card = r := by
  have seed : ∃ A ⊆ B, Branch A ∧ p ⊆ V A ∧ A.card ≤ r := by
    rcases ok with two|shad
    · rcases nr.mp m with ⟨_,A,h,t,c,v⟩|⟨_,A,h,t,c,v⟩
      · exact ⟨A,h,shortBranch a (h.trans b.sub) t (.inl c),v,by omega⟩
      · exact ⟨A,h,shortBranch a (h.trans b.sub) t (.inr c),v,by omega⟩
    · obtain ⟨_,e,he,pe⟩ := sh.mp shad
      exact ⟨{e},singleton_subset_iff.mpr he,.one e,by rwa [singleV],by simpa⟩
  obtain ⟨A,h,br,v,c⟩ := seed
  obtain ⟨R,u,w,z,y⟩ := grow a b br h c hi
  have l := (small a b hk).1
  exact ⟨R,u,(branchCount a w (u.trans b.sub) (by omega)).1,v.trans (monoV z),y⟩

lemma notShadow (_a : Adm k G) (_b : Component G B)
    (m : p ∈ near B) (n : p ∉ shadow B) : 2 ≤ B.card := by
  rcases nr.mp m with ⟨pc,A,h,_,c,v⟩|⟨_,A,h,_,c,_⟩
  · obtain ⟨e,rfl⟩ := card_eq_one.mp c
    rw [singleV] at v
    exact (n (sh.mpr ⟨pc,e,singleton_subset_iff.mp h,v⟩)).elim
  · have := card_le_card h
    omega

-- At size two there is at most one incident pair outside the shadow.
lemma orient (a : Adm k G) (b : Component G B) (hk : 2 ≤ k) (c : B.card = 2)
    (x : p ∈ near B) (y : q ∈ near B) (ne : p ≠ q) :
    p ∈ shadow B ∨ q ∈ shadow B := by
  by_contra! bad
  have t := (small a b hk).2.2
  have s := (branchCount a b.conn b.sub (by omega)).2.1
  have sub : insert p (insert q (shadow B)) ⊆ (V B).powersetCard 2 := by
    intro r hr
    have m : r ∈ near B := by
      rcases mem_insert.mp hr with rfl|u
      · exact x
      rcases mem_insert.mp u with rfl|v
      · exact y
      exact shNear (tripleSub a b.sub) v
    exact mem_powersetCard.mpr (nv m)
  have l := card_le_card sub
  rw [card_insert_of_notMem (by simp [ne,bad.1]),card_insert_of_notMem bad.2,
    card_powersetCard,t,c,show Nat.choose (2+2) 2 = 6 by decide] at l
  omega

def Trim (S : Fam α) (p : Finset α) : Prop :=
  ∃ R ⊆ S, Tight R ∧ p ⊆ V R ∧ R.card + 1 = S.card

lemma joinBound (s : Tight S) (t : Tight T) (d : Disjoint S T)
    (pc : p.card = 2) (x : p ⊆ V S) (y : p ⊆ V T) :
    (V (S ∪ T)).card ≤ (S ∪ T).card + 2 := by
  have i := card_le_card (subset_inter x y)
  have u := counts S T
  have l := s.2
  have m := t.2
  rw [card_union_of_disjoint d]
  omega

-- First crossing of k. The output records distinct triples, not a list with repeats.
theorem truncate (a : Adm k G) (hk : 2 ≤ k) (b : Component G B)
    (s : Tight S) (short : Trim S p) (x : p ⊆ V S) (y : p ∈ near B)
    (d : Disjoint S B) (lt : S.card < k) (cross : k ≤ S.card + B.card) :
    ∃ F ⊆ S ∪ B, F.card = k ∧ (V F).card ≤ k + 2 := by
  by_cases ok : 2 ≤ k - S.card ∨ p ∈ shadow B
  · obtain ⟨R,h,t,v,c⟩ := choosePart a b hk y (r := k - S.card)
      (by omega) (by omega) ok
    have dis := Disjoint.mono_right h d
    have eq : (S ∪ R).card = k := by rw [card_union_of_disjoint dis]; omega
    exact ⟨S ∪ R,union_subset_union Subset.rfl h,eq,
      by rw [← eq]; exact joinBound s t dis (nv y).2 x v⟩
  · push Not at ok
    have two := notShadow a b y ok.2
    obtain ⟨R,h,t,v,c⟩ := choosePart a b hk y (r := 2) (by decide) two (.inl le_rfl)
    obtain ⟨L,u,l,w,z⟩ := short
    have dis := Disjoint.mono u h d
    have eq : (L ∪ R).card = k := by rw [card_union_of_disjoint dis]; omega
    exact ⟨L ∪ R,union_subset_union u h,eq,
      by rw [← eq]; exact joinBound l t dis (nv y).2 w v⟩

lemma closedUnion (s : Closed G S) (t : Closed G T) : Closed G (S ∪ T) := by
  intro e he m
  obtain ⟨p,hp⟩ := m
  rw [shadowUnion] at hp
  obtain ⟨l,r⟩ := mem_inter.mp hp
  rcases mem_union.mp l with x|y
  · exact mem_union_left _ (s e he ⟨p,mem_inter.mpr ⟨x,r⟩⟩)
  · exact mem_union_right _ (t e he ⟨p,mem_inter.mpr ⟨y,r⟩⟩)


lemma apart (a : Adm k G) (b : Component G B) (d : Component G D)
    (ne : B ≠ D) : Disjoint B D := by
  by_contra bad
  obtain ⟨p,hp⟩ := selfMeet a (inter_subset_left.trans b.sub)
    (not_disjoint_iff_nonempty_inter.mp bad)
  exact ne (unique b d (shadowMono inter_subset_left hp) (shadowMono inter_subset_right hp))

-- Equivalence with the maximal connected families of the shadow adjacency graph.
theorem component_iff (a : Adm k G) :
    Component G B ↔ B ⊆ G ∧ Branch B ∧ ∀ D ⊆ G, Branch D → B ⊆ D → D ⊆ B := by
  constructor
  · intro b
    refine ⟨b.sub,b.conn,?_⟩
    intro D h t u
    obtain ⟨p,hp⟩ := selfMeet a b.sub (branchNE b.conn)
    exact absorb b.closed t h ⟨p,mem_inter.mpr ⟨hp,shadowMono u hp⟩⟩
  · rintro ⟨sub,br,maxi⟩
    refine ⟨sub,br,?_⟩
    intro e he m
    by_contra n
    have u := maxi _ (union_subset sub (singleton_subset_iff.mpr he))
      (.add br n m) subset_union_left
    exact n (u (by simp))

theorem componentExists (a : Adm k G) {e : Finset α} (h : e ∈ G) :
    ∃ B, Component G B ∧ e ∈ B := by
  obtain ⟨B,sub,⟨b,m⟩,maxi⟩ := largest (C := G) (fun T => Branch T ∧ e ∈ T)
    ⟨{e},singleton_subset_iff.mpr h,.one e,mem_singleton_self _⟩
  refine ⟨B,(component_iff a).mpr ⟨sub,b,?_⟩,m⟩
  intro D u t v
  exact (eq_of_subset_of_card_le v (maxi D u ⟨t,v m⟩)).symm.subset

-- The two sides of the support of a putative cycle.
structure Core (G : Fam α) (L : Fam α → Prop) (P : Finset α → Prop) : Prop where
  seed : ∃ p, P p
  left : ∀ B, L B → Component G B ∧
    ∃ p q, p ≠ q ∧ P p ∧ P q ∧ p ∈ near B ∧ q ∈ near B
  right : ∀ p, P p → ∃ B D, B ≠ D ∧ L B ∧ L D ∧ p ∈ near B ∧ p ∈ near D

variable {L : Fam α → Prop} {P : Finset α → Prop}

lemma nextBranch (c : Core G L P) (h : P p) (B : Fam α) :
    ∃ D, B ≠ D ∧ L D ∧ p ∈ near D := by
  obtain ⟨D,E,ne,d,e,x,y⟩ := c.right p h
  by_cases eq : B = D
  · exact ⟨E,eq ▸ ne,e,y⟩
  · exact ⟨D,eq,d,x⟩

lemma nextPair (c : Core G L P) (h : L B) (p : Finset α) :
    ∃ q, p ≠ q ∧ P q ∧ q ∈ near B := by
  obtain ⟨_,r,s,ne,d,e,x,y⟩ := c.left B h
  by_cases eq : p = r
  · subst p; exact ⟨s,ne,e,y⟩
  · exact ⟨r,eq,d,x⟩

-- The prefix includes whole branches. The next branch has not been used.
def Prefix (G : Fam α) (L : Fam α → Prop) (S : Fam α) : Prop :=
  Closed G S ∧ Tight S ∧ ∃ p B, L B ∧ Disjoint S B ∧
    p ∈ near B ∧ p ⊆ V S ∧ Trim S p

lemma start (a : Adm k G) (hk : 2 ≤ k) (c : Core G L P) :
    ∃ S ⊆ G, S.card < k ∧ L S ∧ Prefix G L S := by
  obtain ⟨p,hp⟩ := c.seed
  obtain ⟨A,D,ne,u,v,x,y⟩ := c.right p hp
  have ca := (c.left A u).1
  have cd := (c.left D v).1
  have big : ∃ B, L B ∧ 2 ≤ B.card := by
    by_cases h : p ∈ shadow A
    · exact ⟨D,v,notShadow a cd y (fun w => ne (unique ca cd h w))⟩
    · exact ⟨A,u,notShadow a ca x h⟩
  obtain ⟨B,hB,bigB⟩ := big
  obtain ⟨b,r,s,rs,pr,ps,m,n⟩ := c.left B hB
  have usable : ∃ q, P q ∧ q ∈ near B ∧ (2 ≤ B.card-1 ∨ q ∈ shadow B) := by
    by_cases z : B.card = 2
    · rcases orient a b hk z m n rs with l|l
      · exact ⟨r,pr,m,.inr l⟩
      · exact ⟨s,ps,n,.inr l⟩
    · exact ⟨r,pr,m,.inl (by omega)⟩
  obtain ⟨q,pq,mem,ok⟩ := usable
  obtain ⟨E,diff,leE,edge⟩ := nextBranch c pq B
  obtain ⟨R,h,t,w,z⟩ := choosePart a b hk mem (r := B.card-1) (by omega) (by omega) ok
  exact ⟨B,b.sub,(small a b hk).1,hB,b.closed,(small a b hk).2,q,E,leE,apart a b (c.left E leE).1 diff,
    edge,(nv mem).1,R,h,t,w,by omega⟩

-- Before the first crossing, both possible prefix lengths advance together.
lemma advance (a : Adm k G) (hk : 2 ≤ k) (c : Core G L P)
    (sub : S ⊆ G) (cl : Closed G S) (s : Tight S) (lb : L B)
    (d : Disjoint S B) (m : p ∈ near B) (v : p ⊆ V S) (tr : Trim S p)
    (below : S.card + B.card < k) : Prefix G L (S ∪ B) := by
  have b := (c.left B lb).1
  have t := (small a b hk).2
  have pc := (nv m).2
  have pv := (nv m).1
  have i := card_le_card (subset_inter v pv)
  obtain ⟨u,_,ic⟩ := glue a sub b.sub s t d below.le (by omega)
  obtain ⟨q,ne,pq,mq⟩ := nextPair c lb p
  obtain ⟨D,diff,ld,w⟩ := nextBranch c pq B
  have dc := (c.left D ld).1
  have fresh : Disjoint S D := by
    rcases splitClosed a cl dc with h|h
    · have z := subset_inter ((nv w).1.trans (monoV h)) (nv mq).1
      have eqp := eq_of_subset_of_card_le (subset_inter v pv) (by omega)
      have eqq := eq_of_subset_of_card_le z (by rw [ic,(nv mq).2])
      exact (ne (eqp.trans eqq.symm)).elim
    · exact h
  have dis := disjoint_union_left.mpr ⟨fresh,apart a b dc diff⟩
  refine ⟨closedUnion cl b.closed,u,q,D,ld,dis,w,(nv mq).1.trans (monoV subset_union_right),?_⟩
  obtain ⟨R,h,r,z,y⟩ := tr
  have rd := Disjoint.mono_left h d
  have ri := card_le_card (subset_inter z pv)
  have rt := (glue a (h.trans sub) b.sub r t rd (by omega) (by omega)).1
  refine ⟨R ∪ B,union_subset_union h Subset.rfl,rt,
    (nv mq).1.trans (monoV subset_union_right),?_⟩
  rw [card_union_of_disjoint rd,card_union_of_disjoint d]
  omega

def FromBranches (L : Fam α → Prop) (S : Fam α) : Prop :=
  ∀ e ∈ S, ∃ B, L B ∧ e ∈ B

-- A longest prefix must cross k on its next step, even for arbitrarily long cycles.
theorem extractK (a : Adm k G) (hk : 2 ≤ k) (c : Core G L P) :
    ∃ F ⊆ G, F.card = k ∧ (V F).card ≤ k + 2 ∧ FromBranches L F := by
  obtain ⟨A,ha,smallA,la,init⟩ := start a hk c
  obtain ⟨S,sub,⟨lt,src,cl,s,p,B,lb,d,m,v,tr⟩,maxi⟩ := largest (C := G)
    (fun X => X.card < k ∧ FromBranches L X ∧ Prefix G L X)
    ⟨A,ha,smallA,fun e he => ⟨A,la,he⟩,init⟩
  have b := (c.left B lb).1
  have all := union_subset sub b.sub
  have src' : FromBranches L (S ∪ B) := by
    intro e he
    rcases mem_union.mp he with l|r
    · exact src e l
    · exact ⟨B,lb,r⟩
  have cross : k ≤ S.card + B.card := by
    by_contra! below
    have l := maxi _ all ⟨by rw [card_union_of_disjoint d]; exact below,src',
      advance a hk c sub cl s lb d m v tr below⟩
    have z := card_pos.mpr (branchNE b.conn)
    rw [card_union_of_disjoint d] at l
    omega
  obtain ⟨F,h,w,z⟩ := truncate a hk b s tr v m d lt cross
  exact ⟨F,h.trans all,w,z,fun e he => src' e (h he)⟩


-- Vertices outside the actual branch / pair classes are isolated.
abbrev Vertex (α : Type) := Sum (Fam α) (Finset α)

def Inc (G : Fam α) (R : Fam α → Finset α → Prop) : Vertex α → Vertex α → Prop
  | .inl B, .inr p => Component G B ∧ R B p
  | .inr p, .inl B => Component G B ∧ R B p
  | _, _ => False

def graph (G : Fam α) (R : Fam α → Finset α → Prop) : SimpleGraph (Vertex α) where
  Adj := Inc G R
  symm := by constructor; intro x y h; cases x <;> cases y <;> exact h
  loopless := by constructor; intro x; cases x <;> exact id

variable {R : Fam α → Finset α → Prop} {v : Vertex α}

-- Rotate a simple cycle at each of its vertices to obtain two distinct neighbours.
lemma neighbours {β : Type} {H : SimpleGraph β} {u : β} {w : H.Walk u u}
    (cy : w.IsCycle) {x : β} (hx : x ∈ w.support) :
    ∃ y z, y ≠ z ∧ y ∈ w.support ∧ z ∈ w.support ∧ H.Adj x y ∧ H.Adj x z := by
  classical
  let r := w.rotate x hx
  have cr : r.IsCycle := (SimpleGraph.Walk.isCycle_rotate hx).mpr cy
  refine ⟨r.snd,r.penultimate,cr.snd_ne_penultimate,?_,?_,
    r.adj_snd cr.not_nil,(r.adj_penultimate cr.not_nil).symm⟩
  · exact (w.mem_support_rotate_iff x hx).mp (show r.snd ∈ r.support from r.getVert_mem_support 1)
  · exact (w.mem_support_rotate_iff x hx).mp
      (show r.penultimate ∈ r.support from r.getVert_mem_support (r.length-1))

lemma cycleCore (valid : ∀ B p, Component G B → R B p → p ∈ near B)
    {w : (graph G R).Walk v v} (cy : w.IsCycle) :
    Core G (fun B => Sum.inl B ∈ w.support) (fun p => Sum.inr p ∈ w.support) := by
  have side : ∀ B, Sum.inl B ∈ w.support → Component G B ∧
      ∃ p q, p ≠ q ∧ Sum.inr p ∈ w.support ∧ Sum.inr q ∈ w.support ∧
      p ∈ near B ∧ q ∈ near B := by
    intro B hb
    obtain ⟨x,y,ne,hx,hy,i,j⟩ := neighbours cy hb
    cases x with
    | inl => exact False.elim i
    | inr p =>
      cases y with
      | inl => exact False.elim j
      | inr q =>
        change Component G B ∧ R B p at i
        change Component G B ∧ R B q at j
        exact ⟨i.1,p,q,fun h => ne (congrArg Sum.inr h),hx,hy,
          valid B p i.1 i.2,valid B q j.1 j.2⟩
  refine ⟨?_,side,?_⟩
  · have hv := w.start_mem_support
    cases v with
    | inr p => exact ⟨p,hv⟩
    | inl B =>
      obtain ⟨_,p,_,_,h,_⟩ := side B hv
      exact ⟨p,h⟩
  · intro p hp
    obtain ⟨x,y,ne,hx,hy,i,j⟩ := neighbours cy hp
    cases x with
    | inr => exact False.elim i
    | inl B =>
      cases y with
      | inr => exact False.elim j
      | inl D =>
        change Component G B ∧ R B p at i
        change Component G D ∧ R D p at j
        exact ⟨B,D,fun h => ne (congrArg Sum.inl h),hx,hy,
          valid B p i.1 i.2,valid D p j.1 j.2⟩

theorem cycleExtract (a : Adm k G) (hk : 2 ≤ k)
    (valid : ∀ B p, Component G B → R B p → p ∈ near B)
    {w : (graph G R).Walk v v} (cy : w.IsCycle) :
    ∃ F ⊆ G, F.card = k ∧ (V F).card ≤ k + 2 ∧
      ∀ e ∈ F, ∃ B, Sum.inl B ∈ w.support ∧ e ∈ B :=
  extractK a hk (cycleCore valid cy)

theorem acyclic (a : Adm k G) (hk : 2 ≤ k)
    (valid : ∀ B p, Component G B → R B p → p ∈ near B) :
    (graph G R).IsAcyclic := by
  intro x w cy
  obtain ⟨F,h,c,s,_⟩ := cycleExtract a hk valid cy
  have z := (a.2 F h (card_pos.mp (by omega)) c.le).2 c
  omega

-- All possible diamond tips may be included simultaneously.
noncomputable def allPairs (G : Fam α) := graph G (fun B p => p ∈ near B)
theorem lemma52 (a : Adm k G) (hk : 2 ≤ k) : (allPairs G).IsAcyclic :=
  acyclic a hk (fun _ _ _ m => m)

-- Concrete paper construction: each selected diamond is a pair of triples
-- with two common vertices. Its tip is their symmetric difference.
def Tip (e f : Finset α) := (e \ f) ∪ (f \ e)
def selectedGraph (G : Fam α) (choose : Fam α → Finset α → Finset α → Prop) :=
  graph G (fun B p => p ∈ shadow B ∨
    ∃ e ∈ B, ∃ f ∈ B, choose B e f ∧ (e ∩ f).card = 2 ∧ p = Tip e f)

theorem lemma52_selected (a : Adm k G) (hk : 2 ≤ k)
    (choose : Fam α → Finset α → Finset α → Prop) :
    (selectedGraph G choose).IsAcyclic := by
  apply acyclic a hk
  intro B p b m
  rcases m with x|⟨e,he,f,hf,_,i,rfl⟩
  · exact shNear (tripleSub a b.sub) x
  have E := a.1 _ (b.sub he)
  have F := a.1 _ (b.sub hf)
  have ne : e ≠ f := by intro h; subst f; rw [inter_self] at i; omega
  have t := diamond a (b.sub he) (b.sub hf) ne hk i inter_subset_left inter_subset_right
  have d : Disjoint (e \ f) (f \ e) :=
    disjoint_left.mpr fun _ x y => (mem_sdiff.mp x).2 (mem_sdiff.mp y).1
  have pc : (Tip e f).card = 2 := by
    unfold Tip
    rw [card_union_of_disjoint d,card_sdiff,card_sdiff,inter_comm f e]
    omega
  apply nr.mpr
  refine Or.inr ⟨pc,{e,f},?_,t,by simp [ne],?_⟩
  · intro z hz; simp at hz; grind
  · rw [twoV]; exact union_subset_union sdiff_subset sdiff_subset

-- Remove the isolated ambient labels, retaining precisely branches and pairs.
def vertices (G : Fam α) : Set (Vertex α) :=
  {x | match x with
       | .inl B => Component G B
       | .inr p => p.card = 2}

theorem lemma52_paper (a : Adm k G) (hk : 2 ≤ k)
    (choose : Fam α → Finset α → Finset α → Prop) :
    ((selectedGraph G choose).induce (vertices G)).IsAcyclic :=
  (lemma52_selected a hk choose).induce _

#print axioms component_iff
#print axioms componentExists
#print axioms grow
#print axioms small
#print axioms choosePart
#print axioms orient
#print axioms truncate
#print axioms start
#print axioms advance
#print axioms extractK
#print axioms cycleCore
#print axioms cycleExtract
#print axioms acyclic
#print axioms lemma52
#print axioms lemma52_selected
#print axioms lemma52_paper
end BES.Incidence
end

