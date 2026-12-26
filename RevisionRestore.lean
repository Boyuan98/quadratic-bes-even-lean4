module
public import Paper
@[expose] public section
/-!
Lemma 6.3 of the revised paper. The parameter allowSix enables the
non-nested choice at d = 6. The 18/24 preference is used only at d = 12.
All three choices are sequences of actual edge sets, with no extremal
or overlap bounds assumed. Some arguments are adapted from NineChain,
NineOverlap and NineRegion in the original development.
-/
namespace BES.Revision.Restore
open Finset Block Incidence Six LinkCount Nine External
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {H J B X T : Fam α}
  {d m i j n : ℕ} {b u : Pack α} {I E : Finset (Pack α)}
  {allowSix : Bool} {l : List (Pack α)}

def start (n : ℕ) := if half n ≤ 6 then 4 else half n

/-- Every inclusion in [4,n] is required except that from 5 to 6. -/
structure Fork (n : ℕ) (B X : Fam α) : Prop where
  large : 7 ≤ n
  seq : ∃ f : ℕ → Fam α, f (start n) = X ∧ f n = B ∧
    (∀ i, 4 ≤ i → i ≤ n → Tight (f i) ∧ (f i).card = 6*i) ∧
    ∀ i j, 4 ≤ i → i ≤ j → j ≤ n → (i ≠ 5 ∨ j ≠ 6) → f i ⊆ f j

lemma Fork.info (h : Fork n B X) :
    Tight B ∧ B.card = 6*n ∧ Tight X ∧ X ⊆ B ∧
    ∀ i, half n ≤ i → i ≤ n → ∃ Y ⊆ B, Tight Y ∧ Y.card = 6*i ∧ X ⊆ Y := by
  have hn := h.large
  obtain ⟨f,rfl,rfl,t,g⟩ := h.seq
  have hp : 4 ≤ half n := by unfold half;omega
  have hs : 4 ≤ start n ∧ start n ≤ half n ∧ start n ≠ 5 := by
    unfold start;split <;> omega
  have z := halfLe n
  exact ⟨(t n (by omega) le_rfl).1,(t n (by omega) le_rfl).2,
    (t _ hs.1 (by omega)).1,g _ _ hs.1 (by omega) le_rfl (.inl hs.2.2),
    fun i x y => ⟨_,g _ _ (by omega) y le_rfl (.inr (by omega)),(t i (by omega) y).1,
      (t i (by omega) y).2,g _ _ hs.1 (by omega) y (.inl hs.2.2)⟩⟩

lemma Fork.append (h : Fork n B X) (s : B ⊆ T) (t : Tight T) (e : T.card = 6*(n+1)) :
    ∃ Y, Fork (n+1) T Y := by
  have hn := h.large
  obtain ⟨f,_,rfl,z,w⟩ := h.seq
  let g := fun i => if i ≤ n then f i else T
  refine ⟨_,⟨by omega,g,rfl,by simp [g],?_,?_⟩⟩
  · intro i x y
    unfold g
    split
    · exact z i x (by assumption)
    exact ⟨t,by rw [show i=n+1 by omega,e]⟩
  intro i j x y l o
  unfold g
  split_ifs <;> first | exact Subset.rfl | exact w i j x y (by omega) o |
    exact (w i n x (by omega) le_rfl (.inr (by omega))).trans s | omega

def allowed (allowSix : Bool) (d n : ℕ) (B X : Fam α) :=
  (Nine.Chain d n B X ∨ Special d n B X) ∨ (allowSix = true ∧ d = 6 ∧ Fork n B X)

lemma advance (h : allowed allowSix d n B X) (s : B ⊆ T) (t : Tight T)
    (e : T.card = d*(n+1)) : ∃ Y, allowed allowSix d (n+1) T Y := by
  rcases h with k|⟨en,rfl,g⟩
  · obtain ⟨Y,y⟩ := Nine.append k s t e
    exact ⟨Y,.inl (.inl y)⟩
  obtain ⟨Y,y⟩ := g.append s t e
  exact ⟨Y,.inr ⟨en,rfl,y⟩⟩

structure Available (allowSix : Bool) (d m : ℕ) (H : Fam α) (b : Pack α) : Prop where
  sub : b.B ⊆ H
  size : b.a < m
  kind : allowed allowSix d b.a b.B b.X

lemma Available.pos (h : Available allowSix d m H b) : 1 ≤ b.a := by
  rcases h.kind with (c|s)|⟨_,_,f⟩
  · exact c.pos
  · exact s.2.1.symm ▸ (by decide : 1 ≤ (2:ℕ))
  have := f.large;omega

lemma Available.top (h : Available allowSix d m H b) : Tight b.B := by
  rcases h.kind with (c|s)|⟨_,_,f⟩
  · exact c.info.1
  · exact s.2.2.2.1
  exact f.info.1

lemma Available.card (h : Available allowSix d m H b) : b.B.card = d*b.a := by
  rcases h.kind with (c|s)|⟨_,rfl,f⟩
  · exact c.info.2.1
  · rw [s.1,s.2.1,s.2.2.2.2.1]
  exact f.info.2.1

lemma Available.small (h : Available allowSix d m H b) : b.X ⊆ b.B := by
  rcases h.kind with (c|s)|⟨_,_,f⟩
  · exact c.info.2.2.2.2.1
  · exact s.2.2.1
  exact f.info.2.2.2.1

lemma Available.tight (h : Available allowSix d m H b) : Tight b.X := by
  rcases h.kind with (c|s)|⟨_,_,f⟩
  · exact c.info.2.2.1
  · exact s.2.2.2.2.2.1
  exact f.info.2.2.1

lemma Available.tiny (h : Available allowSix d m H b) (x : b.a ≤ 2)
    (n : ¬ Special d b.a b.B b.X) : b.X.card = d := by
  have := h.pos
  rcases h.kind with (c|s)|⟨_,_,f⟩
  · rw [c.info.2.2.2.1,show half b.a = 1 by unfold half;omega,mul_one]
  · contradiction
  have := f.large; omega

lemma Available.range (h : Available allowSix d m H b) :
    floor2 d b ≤ b.a+1 ∧ floor2 d b ≤ 2*b.a := by
  have := h.pos
  unfold floor2 half
  split
  next v => rw [v.2.1];decide
  omega

lemma Available.choices (h : Available allowSix d m H b) (v : avail (floor2 d b) b.a j) :
    ∃ T ⊆ b.B, Tight T ∧ 2*T.card = d*j ∧ b.area ⊆ allP T := by
  rcases h.kind with g|⟨_,rfl,f⟩
  · exact Nine.choices (m:=m) (H:=H) ⟨h.sub,h.size,g⟩ v
  have n : ¬ Special 6 b.a b.B b.X := fun v => by have := v.1;omega
  unfold avail floor2 at v
  rw [ite_eq_right n] at v
  obtain ⟨Y,s,t,e,u⟩ := f.info.2.2.2.2 (j/2) (by omega) (by omega)
  exact ⟨_,s,t,by omega,allMono u⟩

structure Choice (allowSix : Bool) (d m : ℕ) (H : Fam α) (b : Pack α) : Prop
    extends Available allowSix d m H b where
  largest : ∀ u, Available allowSix d m H u → u.a ≤ b.a
  prefer : b.a = 2 → ∀ T ⊆ H, ∀ Y, Special d 2 T Y → Special d b.a b.B b.X

lemma choose (can : ∃ u, Available allowSix d m H u) :
    ∃ b, Choice allowSix d m H b := by
  let possible := fun n => ∃ u, Available allowSix d m H u ∧ u.a = n
  obtain ⟨u,g⟩ := can
  obtain ⟨i,h,v⟩ := exists_max_image ((range m).filter possible) id
    ⟨u.a,mem_filter.mpr ⟨mem_range.mpr g.size,u,g,rfl⟩⟩
  obtain ⟨l,b,k,rfl⟩ := mem_filter.mp h
  have mx : ∀ t, Available allowSix d m H t → t.a ≤ b.a :=
    fun t z => v t.a (mem_filter.mpr ⟨mem_range.mpr z.size,t,z,rfl⟩)
  by_cases e : b.a = 2 ∧ ∃ T ⊆ H, ∃ Y, Special d 2 T Y
  · obtain ⟨c,T,t,Y,y⟩ := e
    refine ⟨⟨T,Y,2⟩,⟨⟨t,by simpa only [c] using k.size,.inl (.inr y)⟩,?_,?_⟩⟩
    · exact fun u a => (mx u a).trans c.le
    exact fun _ _ _ _ _ => y
  exact ⟨b,⟨k,mx,fun a T t Y y => False.elim (e ⟨a,T,t,Y,y⟩)⟩⟩

/-- The actual greedy removal, including termination. -/
inductive Procedure (allowSix : Bool) (d m : ℕ) : Fam α → List (Pack α) → Prop
| done {H : Fam α} (stop : ¬ ∃ b, Available allowSix d m H b) : Procedure allowSix d m H []
| step {H : Fam α} {b : Pack α} {l : List (Pack α)} (chosen : Choice allowSix d m H b)
    (tail : Procedure allowSix d m (H \ b.B) l) : Procedure allowSix d m H (b::l)

theorem terminates (allowSix : Bool) (d m : ℕ) (H : Fam α) :
    ∃ l, Procedure allowSix d m H l := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases h : ∃ b, Available allowSix d m H b
    · obtain ⟨b,g⟩ := choose h
      obtain ⟨l,s⟩ := ih _ (sdiff_ssubset g.sub g.toAvailable.top.1)
      exact ⟨b::l,.step g s⟩
    exact ⟨[],.done h⟩

theorem outside (a : Adm (d*m) H) (h : Choice allowSix d m H b) :
    Outside (d*m) d H b.B (H \ b.B) := by
  have c := h.toAvailable.card
  have slack : b.B.card + d ≤ d*m := by
    rw [c,← Nat.mul_succ]
    exact Nat.mul_le_mul_left d h.size
  refine ⟨a,h.sub,sdiff_subset,h.toAvailable.top,disjoint_sdiff_self_right,slack,?_⟩
  intro T s e
  by_contra! bad
  have sub := union_subset h.sub (s.trans sdiff_subset)
  have dis := card_union_of_disjoint (Disjoint.mono_right s disjoint_sdiff_self_right)
  have ne := h.toAvailable.top.1.mono (show b.B ⊆ b.B ∪ T from subset_union_left)
  have v := card_sdiff_add_card_inter (V T) (V b.B)
  have u := counts b.B T
  rw [inter_comm] at v
  have z := h.toAvailable.top.2
  have low := (a.2 _ sub ne (by omega)).1
  have t : Tight (b.B ∪ T) := ⟨ne,by omega⟩
  have y := tightSmall a sub t (by omega)
  have eq : (b.B ∪ T).card = d*(b.a+1) := by rw [Nat.mul_succ];omega
  rw [eq] at y
  obtain ⟨Y,g⟩ := advance h.kind subset_union_left t eq
  have lt : b.a+1 < m := by by_contra! bad;exact y.not_ge (Nat.mul_le_mul_left d bad)
  have := h.largest ⟨_,Y,b.a+1⟩ ⟨sub,lt,g⟩
  change b.a+1 ≤ b.a at this
  omega

lemma extendBundle (a : Adm (d*m) H) (ok : ∀ z ∈ I, Available allowSix d m H z)
    (pw : (I : Set (Pack α)).PairwiseDisjoint Pack.B)
    (sub : E ⊆ I) (g : Bundle d m E) (u : b ∈ I) (n : b ∉ E)
    (join : (b.area ∩ base E).Nonempty) (lim : floor2 d b + low2 d E ≤ 2*m) :
    Bundle d m (insert b E) := by
  have h := ok b u
  have dis : Disjoint b.B (tops E) := by
    apply disjoint_left.mpr
    intro e i j
    obtain ⟨z,y,v⟩ := mem_biUnion.mp j
    exact disjoint_left.mp (pw u (sub y) (fun eq => n (eq.symm ▸ y))) i v
  have l : tops E ⊆ H := biUnion_subset.mpr fun z y => (ok z (sub y)).sub
  have a1 : low2 d E ≤ 2*hi E := by
    unfold hi
    rw [mul_sum]
    exact sum_le_sum fun z y => (ok z (sub y)).range.2
  have a2 := h.range.2
  have aux : ∀ j, avail (floor2 d b + low2 d E) (b.a + hi E) j → j ≤ 2*m →
      j < 2*m ∧ (b.area ∩ base E).card ≤ 1 ∧
      ∃ T ⊆ tops (insert b E), Tight T ∧ 2*T.card = d*j ∧ base (insert b E) ⊆ allP T := by
    intro j v y
    obtain ⟨i,k,vi,vk,e⟩ := splitIndex a2 a1 v
    obtain ⟨B,s,t,sz,vb⟩ := h.choices vi
    obtain ⟨T,z,w,ts,vt⟩ := g.get k vk
    have ds := Disjoint.mono s z dis
    have inc := inter_subset_inter vb vt
    have eq : 2*(B.card+T.card)=d*j := by rw [mul_add,sz,ts,← mul_add,e]
    have bound := Nat.mul_le_mul_left d y
    rw [mul_left_comm d 2] at bound
    obtain ⟨f,sm,count⟩ := meetGlue a (s.trans h.sub) t (z.trans l) w ds (by omega) (join.mono inc)
    refine ⟨?_,(card_le_card inc).trans count,B ∪ T,?_,f,?_,?_⟩
    · by_contra! bad
      rw [show j = 2*m by omega,mul_left_comm] at eq
      omega
    · unfold tops;rw [biUnion_insert];exact union_subset_union s z
    · rw [card_union_of_disjoint ds,eq]
    · unfold base;rw [biUnion_insert]
      exact union_subset (vb.trans (allMono subset_union_left)) (vt.trans (allMono subset_union_right))
  have bound : b.a+hi E < m := by
    by_contra! bad
    exact (lt_irrefl (2*m)) (aux (2*m) ⟨lim,by omega,.inl (by omega)⟩ le_rfl).1
  have eq : hi (insert b E) = b.a + hi E := sum_insert n
  refine ⟨eq.symm ▸ bound,?_,?_⟩
  · have c := (aux (2*(b.a+hi E)) ⟨by omega,le_rfl,.inl (by omega)⟩ (by omega)).2.1
    have w := g.cost
    have y := card_union_add_card_inter b.area (base E)
    unfold volume base at *
    rw [sum_insert n,biUnion_insert,card_insert_of_notMem n]
    omega
  intro j e
  have le : low2 d (insert b E) = floor2 d b + low2 d E := sum_insert n
  rw [le,eq] at e
  exact (aux j e (e.2.1.trans (by omega))).2.2

theorem overlapBound (a : Adm (d*m) H) (ok : ∀ z ∈ I, Available allowSix d m H z)
    (pw : (I : Set (Pack α)).PairwiseDisjoint Pack.B) :
    volume I ≤ (base I).card + I.card ∧
    (I.Nonempty → volume I + 1 ≤ (base I).card + I.card) := by
  induction I using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl|n
    · simp [volume]
    obtain ⟨b,u,mx⟩ := exists_max_image D Pack.a n
    have h := ok b u
    let P := fun E : Finset (Pack α) => b ∈ E ∧ Bundle d m E
    have seed : P {b} := by
      refine ⟨by simp,?_⟩
      constructor
      · simpa [hi] using h.size
      · simp [volume,base]
      intro j v
      simp only [low2,hi,sum_singleton] at v
      simpa [tops,base] using h.choices v
    obtain ⟨E,v,maxi⟩ := exists_max_image (D.powerset.filter P) card
      ⟨{b},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr u),seed⟩⟩
    obtain ⟨s,r,g⟩ := mem_filter.mp v
    have sub := mem_powerset.mp s
    have sep : Disjoint (base (D \ E)) (base E) := by
      apply disjoint_left.mpr
      intro p i j
      obtain ⟨z,q,y⟩ := mem_biUnion.mp i
      obtain ⟨l,o⟩ := mem_sdiff.mp q
      have lim : floor2 d z + low2 d E ≤ 2*m := by
        have less : low2 d (E.erase b) ≤ 2*hi (E.erase b) := by
          unfold hi;rw [mul_sum]
          exact sum_le_sum fun w x => (ok w (sub (mem_of_mem_erase x))).range.2
        have v1 : floor2 d b + low2 d (E.erase b) = low2 d E := add_sum_erase _ _ r
        have v2 : b.a + hi (E.erase b) = hi E := add_sum_erase _ Pack.a r
        have := mx z l
        have := g.bound
        have := (ok z l).range.1
        have := h.range.1
        omega
      have plus := extendBundle a ok pw sub g l o ⟨p,mem_inter.mpr ⟨y,j⟩⟩ lim
      have f := maxi (insert z E) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset l sub),
        mem_insert_of_mem r,plus⟩)
      rw [card_insert_of_notMem o] at f
      omega
    have lt : D \ E ⊂ D := ⟨sdiff_subset,fun e => (mem_sdiff.mp (e u)).2 r⟩
    have x := ih _ lt (fun z m => ok z (mem_sdiff.mp m).1)
      (fun _ i _ j => pw (mem_sdiff.mp i).1 (mem_sdiff.mp j).1)
    have e : base D = base (D \ E) ∪ base E := by unfold base;rw [← union_biUnion,sdiff_union_of_subset sub]
    have c := g.cost
    have vv : volume (D \ E) + volume E = volume D := sum_sdiff sub
    have cc := card_sdiff_add_card_eq_card sub
    rw [e,card_union_of_disjoint sep]
    constructor
    · omega
    intro _
    omega

theorem overlap63 (a : Adm (d*m) H) (ok : ∀ z ∈ I, Available allowSix d m H z)
    (pw : (I : Set (Pack α)).PairwiseDisjoint Pack.B) :
    volume I ≤ (base I).card + I.card := (overlapBound a ok pw).1

/-- The pair set D_i has at least 2d elements at an ordinary choice with a_i=2. -/
theorem manySpare (a : Adm (d*m) H) (h : Available allowSix d m H b)
    (two : b.a=2) (ns : ¬ Special d b.a b.B b.X) : 2*d ≤ (spare d b).card := by
  have x := h.tiny two.le ns
  have c := h.card
  rw [two] at c
  have y := card_sdiff_add_card_eq_card h.small
  have lt := Nat.mul_le_mul_left d h.size.le
  rw [two] at lt
  have z := spareArea (B:=b.B \ b.X) a (h.small.trans h.sub) h.tight
    (sdiff_subset.trans h.sub) disjoint_sdiff_self_left (by omega)
  rw [spare,ite_eq_right ns,Six.extra,ite_eq_left two]
  exact (show 2*d = 2*(b.B \ b.X).card by omega).trans_le z

lemma laterArea (a : Adm (d*m) H) (h : Choice allowSix d m H b)
    (j : Available allowSix d m (H \ b.B) u) : Disjoint (spare d b) u.area := by
  by_cases sp : Special d b.a b.B b.X
  · simp [spare,sp]
  by_cases e : b.a = 2
  · have sub := j.sub.trans sdiff_subset
    have y := h.largest u ⟨sub,j.size,j.kind⟩
    have n : ¬ Special d u.a u.B u.X := by
      intro v
      have k : Special d 2 u.B u.X := v.2.1 ▸ v
      exact sp (h.prefer e _ sub _ k)
    have x := j.tiny (y.trans e.le) n
    have cut := (outside a h).excluded u.X (j.small.trans j.sub) x
    apply disjoint_left.mpr
    intro p i r
    obtain ⟨v,c⟩ := mem_powersetCard.mp (shadowP (spareShadow i))
    have z := card_le_card (subset_inter (mem_powersetCard.mp r).1 v)
    rw [card_sdiff,inter_comm,j.tight.2] at cut
    omega
  simp [spare,sp,Six.extra,e]

lemma Procedure.available (s : Procedure allowSix d m H l) :
    ∀ u ∈ l.toFinset, Available allowSix d m H u := by
  induction s with
  | done => simp
  | @step H b l h t ih =>
    intro u v
    rw [List.toFinset_cons] at v
    rcases mem_insert.mp v with rfl|w
    · exact h.toAvailable
    have g := ih u w
    exact ⟨g.sub.trans sdiff_subset,g.size,g.kind⟩

lemma Procedure.apart (s : Procedure allowSix d m H l) :
    (l.toFinset : Set (Pack α)).PairwiseDisjoint Pack.B := by
  induction s with
  | done => simp
  | @step H b l h t ih =>
    have sep (v : Pack α) (x : v ∈ l.toFinset) : Disjoint b.B v.B :=
      Disjoint.mono_right (t.available v x).sub disjoint_sdiff_self_right
    rw [List.toFinset_cons]
    intro u i v j ne
    change u ∈ insert b l.toFinset at i
    change v ∈ insert b l.toFinset at j
    rcases mem_insert.mp i with rfl|x <;> rcases mem_insert.mp j with rfl|y
    · contradiction
    · exact sep _ y
    · exact (sep _ x).symm
    · exact ih x y ne

def after (H : Fam α) : List (Pack α) → Fam α
  | [] => H
  | b :: l => after (H \ b.B) l

lemma afterSub (H : Fam α) (l : List (Pack α)) : after H l ⊆ H := by
  induction l generalizing H with
  | nil => exact Subset.rfl
  | cons b l ih => exact (ih _).trans sdiff_subset

lemma atStep (a : Adm (d*m) H) (u v : List (Pack α))
    (s : Procedure allowSix d m H (u ++ b :: v)) :
    Choice allowSix d m (after H u) b ∧ Adm (d*m) (after H u) := by
  induction u generalizing H with
  | nil =>
    cases s with
    | step h _ => exact ⟨h,a⟩
  | cons y u ih =>
    cases s with
    | step _ t => exact ih (restricted a sdiff_subset) t

lemma finished (s : Procedure allowSix d m H l) :
    ¬ ∃ b, Available allowSix d m (after H l) b := by
  induction s with
  | done h => exact h
  | step _ _ ih => exact ih

lemma noTightD (hm : 2 ≤ m) (s : Procedure allowSix d m H l) (B : Fam α)
    (b : B ⊆ after H l) (t : Tight B) : B.card ≠ d := by
  intro z
  exact finished s ⟨⟨B,B,1⟩,b,hm,.inl (.inl (Nine.one t z))⟩

def restored (d : ℕ) (l : List (Pack α)) := l.toFinset.biUnion (zone d)

/-- Local terms on the right of Lemma 6.3, including the unit of slack. -/
def estimate (d : ℕ) (w : Finset α → ℝ) (H : Fam α) : List (Pack α) → ℝ
  | [] => 0
  | b :: l =>
    (∑ p ∈ zone d b, (1 - if p ∈ shadow (H \ b.B) then 1 else w p)) - 1
      + estimate d w (H \ b.B) l

lemma supported (s : Procedure allowSix d m H l) :
    restored d l ⊆ pairs H (d*m) ∧ restored d l ⊆ shadow H ∪ base l.toFinset := by
  constructor
  · intro p y
    obtain ⟨b,z,r⟩ := mem_biUnion.mp y
    have g := s.available b z
    have inside : zone d b ⊆ allP b.B := union_subset (allMono g.small) (spareShadow.trans shadowP)
    obtain ⟨v,c⟩ := mem_powersetCard.mp (inside r)
    exact memPairs.mpr ⟨_,Nat.mul_le_mul_left _ g.size.le,c,b.B,g.sub,g.top,g.card,v⟩
  intro p y
  obtain ⟨b,z,r⟩ := mem_biUnion.mp y
  rcases mem_union.mp r with m|x
  · exact mem_union_right _ (mem_biUnion.mpr ⟨b,z,m⟩)
  exact mem_union_left _ (shadowMono (s.available b z).sub (spareShadow x))

lemma surviving (a : Adm (d*m) H) (h : Choice allowSix d m H b)
    (t : Procedure allowSix d m (H \ b.B) l) :
    (zone d b \ shadow (H \ b.B)) ∩ restored d l ⊆ b.area ∩ base l.toFinset := by
  intro p z
  obtain ⟨i,j⟩ := mem_inter.mp z
  obtain ⟨r,y⟩ := mem_sdiff.mp i
  have e := (mem_union.mp ((supported t).2 j)).resolve_left y
  obtain ⟨u,s,g⟩ := mem_biUnion.mp e
  have no := disjoint_right.mp (laterArea a h (t.available u s)) g
  exact mem_inter.mpr ⟨(mem_union.mp r).resolve_right no,e⟩

lemma oneStep (a : Adm (d*m) H) (h : Choice allowSix d m H b)
    (t : Procedure allowSix d m (H \ b.B) l) (w : Finset α → ℝ)
    (ok : ∀ p, 0 ≤ w p ∧ w p ≤ 1) :
    (∑ p ∈ zone d b, (1 - if p ∈ shadow (H \ b.B) then 1 else w p))
      + (∑ p ∈ restored d l, (1-w p))
    ≤ (∑ p ∈ restored d (b :: l), (1-w p)) + (b.area ∩ base l.toFinset).card := by
  let N := zone d b \ shadow (H \ b.B)
  let Z := restored d l
  have e : (∑ p ∈ zone d b, (1 - if p ∈ shadow (H \ b.B) then 1 else w p)) =
      ∑ p ∈ N, (1-w p) := by
    have eq : N = (zone d b).filter (fun p => p ∉ shadow (H \ b.B)) := by
      ext; simp [N]
    rw [eq,sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases e : p ∈ shadow (H \ b.B) <;> simp [e]
  have up : N ∪ Z ⊆ restored d (b::l) := by
    unfold restored
    rw [List.toFinset_cons,biUnion_insert]
    exact union_subset_union sdiff_subset Subset.rfl
  have cost : (∑ p ∈ N ∩ Z, (1-w p)) ≤ ((b.area ∩ base l.toFinset).card:ℝ) := by
    calc
      _ ≤ ∑ _p ∈ N ∩ Z, (1:ℝ) := sum_le_sum fun p _ => sub_le_self _ (ok p).1
      _ = ((N ∩ Z).card:ℝ) := by simp
      _ ≤ _ := by exact_mod_cast card_le_card (surviving a h t)
  rw [e,← sum_union_inter]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg up fun p _ _ => sub_nonneg.mpr (ok p).2) cost

lemma accounting (a : Adm (d*m) H) (s : Procedure allowSix d m H l) (w : Finset α → ℝ)
    (ok : ∀ p, 0 ≤ w p ∧ w p ≤ 1) :
    estimate d w H l + l.length + (base l.toFinset).card ≤
      (∑ p ∈ restored d l, (1-w p)) + volume l.toFinset := by
  induction s with
  | done => simp [estimate,restored,base,volume]
  | @step H b l h t ih =>
    have out : b ∉ l.toFinset := by
      intro i
      obtain ⟨e,m⟩ := h.toAvailable.top.1
      exact (mem_sdiff.mp ((t.available b i).sub m)).2 m
    have step := oneStep a h t w ok
    have area : ((b.area ∪ base l.toFinset).card:ℝ) + (b.area ∩ base l.toFinset).card =
        (b.area.card:ℝ) + (base l.toFinset).card := by
      exact_mod_cast card_union_add_card_inter b.area (base l.toFinset)
    have u : base (insert b l.toFinset) = b.area ∪ base l.toFinset := by
      unfold base;rw [biUnion_insert]
    have v : volume (insert b l.toFinset) = b.area.card + volume l.toFinset := sum_insert out
    rw [estimate,List.length_cons,List.toFinset_cons,u,v]
    simp only [Nat.cast_add,Nat.cast_one]
    linarith only [step,area,ih (restricted a sdiff_subset)]

/-- The full uniform statement. Here X is the edge set spanning X_i.
    Both the weight and the procedure are arbitrary subject to the rules
    in Section 6.1. No pair-disjointness is required as input. -/
theorem lemma63 (hm : 2 ≤ m) (a : Adm (d*m) H) (s : Procedure allowSix d m H l) :
    (∀ B ⊆ after H l, Tight B → B.card ≠ d) ∧
    (∀ u b v, l = u ++ b :: v →
      (∀ T ⊆ after H u \ b.B, T.card = d → d < (V T \ V b.B).card) ∧
      (b.a=2 → ¬ Special d b.a b.B b.X → 2*d ≤ (spare d b).card)) ∧
    restored d l ⊆ pairs H (d*m) ∧
    ∀ w : Finset α → ℝ, (∀ p, 0 ≤ w p ∧ w p ≤ 1) →
      estimate d w H l ≤ ∑ p ∈ restored d l, (1-w p) := by
  refine ⟨noTightD hm s,?_,(supported s).1,?_⟩
  · intro u b v e
    subst l
    obtain ⟨x,y⟩ := atStep a u v s
    exact ⟨(outside y x).excluded,manySpare y x.toAvailable⟩
  intro w ok
  have z := accounting a s w ok
  have eq := overlap63 a s.available s.apart
  have cap : (volume l.toFinset:ℝ) ≤ (base l.toFinset).card + (l.length:ℝ) := by
    exact_mod_cast eq.trans (Nat.add_le_add_left (List.toFinset_card_le l) _)
  linarith

variable {w : Finset α → ℝ} {c r z : ℝ} {G : Fam α}

/-- If each step pays for its own edges after the allowance of one,
    the weights of the final system suffice for the initial system. -/
theorem totalGain (a : Adm (d*m) H) (s : Procedure allowSix d m H l)
    (pay : ∀ J ⊆ H, ∀ b, Choice allowSix d m J b → after H l ⊆ J \ b.B →
      c * b.B.card ≤
        (∑ p ∈ zone d b, (1 - if p ∈ shadow (J \ b.B) then 1 else w p))-1) :
    c*H.card ≤ c*(after H l).card + estimate d w H l := by
  induction s with
  | done => simp [estimate,after]
  | @step H b l h t ih =>
    have q := ih (restricted a sdiff_subset)
      (fun J i => pay _ (i.trans sdiff_subset))
    have k := pay H Subset.rfl b h (afterSub (H \ b.B) l)
    have eq : ((H \ b.B).card:ℝ) + b.B.card = (H.card:ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card h.sub
    rw [estimate,after]
    linarith only [q,k,congrArg (fun x => c*x) eq]

lemma massBound (a : Adm (d*m) H) (hm : 2 ≤ m)
    (s : Procedure allowSix d m H l) (wt : Weights (d*m) (after H l) c w)
    (cost : c*H.card ≤ c*(after H l).card + estimate d w H l) :
    c*H.card ≤ ((pairs H (d*m)).card:ℝ) := by
  obtain ⟨_,_,inc,gain⟩ := lemma63 hm a s
  have t := wt.mass.trans (sum_le_sum_of_subset_of_nonneg
    (monoPairs (afterSub H l) le_rfl) (fun p _ _ => (wt.val p).1))
  have u := gain w wt.val
  have v := sum_le_sum_of_subset_of_nonneg (f:=fun p => 1-w p) inc
    (fun p _ _ => sub_nonneg.mpr (wt.val p).2)
  have bound := u.trans v
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at bound
  linarith only [bound,t,cost]

/-- With the non-nested six-edge option switched off, an admissible
    terminal system is residual in the sense of Section 9. -/
lemma residual (a : Adm (d*m) H) (hm : 2 ≤ m)
    (s : Procedure false d m H l) : Residual d m (after H l) := by
  have g := restricted a (afterSub H l)
  have le : d ≤ d*m := by simpa using Nat.mul_le_mul_left d (by omega : 1 ≤ m)
  refine ⟨⟨g.1,?_⟩,g,?_,?_⟩
  · intro T sub ne len
    have lo := (g.2 T sub ne (len.trans le)).1
    refine ⟨lo,?_⟩
    intro e
    by_contra! z
    exact noTightD hm s _ sub ⟨ne,by omega⟩ e
  · intro n _ p B sub X y
    exact finished s ⟨⟨B,X,n⟩,sub,p,.inl (.inl y)⟩
  intro eq _ B sub X small top num t u
  subst d
  have lt := tightSmall g sub top (by omega)
  exact finished s ⟨⟨B,X,2⟩,sub,(by change 2 < m;omega),
    .inl (.inr ⟨rfl,rfl,small,top,num,t,u⟩)⟩

lemma asPick (h : Choice false d m H b) : Pick d m H b := by
  have k := h.kind.resolve_right (fun z => Bool.false_ne_true z.1)
  exact ⟨h.sub,h.size,k,fun j n T Y z => h.largest ⟨T,Y,j⟩ ⟨z.1,n,.inl z.2⟩,h.prefer⟩

lemma payment (a : Adm (d*m) H) (h : Choice false d m H b)
    (v : Params d m c r z) (sub : G ⊆ H \ b.B)
    (wt : Weights (d*m) G c w) (loc : Local d m G r z w) :
    c * b.B.card ≤
      (∑ p ∈ zone d b, (1 - if p ∈ shadow (H \ b.B) then 1 else w p))-1 := by
  have pick := asPick h
  let S := keep d b (H \ b.B) w r
  have good : ∀ p ∈ S, w p ≤ r ∧ p ∉ shadow (H \ b.B) := by
    intro p y
    obtain ⟨u,n⟩ := mem_sdiff.mp y
    exact not_or.mp (fun z => n (mem_filter.mpr ⟨zoneSub pick u,z⟩)) |>.imp_left le_of_not_gt
  have h₁ := stepCost a v pick sub loc
  have h₂ : (1-r)*S.card ≤ ∑ p ∈ zone d b, (1 - if p ∈ shadow (H \ b.B) then 1 else w p) := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show S ⊆ zone d b from sdiff_subset) ?_)
    · apply sum_le_sum
      intro p t
      rw [ite_eq_right (good p t).2]
      exact sub_le_sub_left (good p t).1 1
    intro p _ _
    split
    · norm_num
    exact sub_nonneg.mpr (wt.val p).2
  exact le_sub_iff_add_le.mpr (h₁.trans h₂)

/-- Theorem 9.1 by the new restoration lemma. This proof does not invoke
    the original total-cost theorem. -/
theorem theorem91Via63 (v : Params d m c r z) (input : Input α d m c r z)
    (a : Adm (d*m) H) : c * H.card ≤ ((pairs H (d*m)).card:ℝ) := by
  by_cases hm : 2 ≤ m
  · obtain ⟨l,s⟩ := terminates false d m H
    obtain ⟨w,wt,loc⟩ := input (after H l) (residual a hm s)
    exact massBound a hm s wt (totalGain a s
      (fun _ sub _ h tail => payment (restricted a sub) h v tail wt loc))
  have le := v.hm
  have e : m=1 := by omega
  subst m
  have g : Adm d H := by simpa using a
  have stop : Residual d 1 H := ⟨g,a,fun _ _ _ => by omega,fun _ _ => by omega⟩
  obtain ⟨w,wt,_⟩ := input H stop
  have cap := sum_le_sum (s:=pairs H (d*1)) fun p _ => (wt.val p).2
  rw [sum_const,nsmul_eq_mul] at cap
  exact wt.mass.trans (by simpa only [mul_one] using cap)

end
end BES.Revision.Restore
end
