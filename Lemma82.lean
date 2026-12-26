module
public import EvenBES
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
@[expose] public section
open Finset
namespace BES
namespace Block
variable {α : Type} [DecidableEq α] {G C S T : Fam α} {e f p : Finset α} {k : ℕ}
open scoped Classical
noncomputable def shadow (C : Fam α) : Fam α :=
  (V C).powersetCard 2 |>.filter (fun p => ∃ e ∈ C, p ⊆ e)
noncomputable def near (C : Fam α) : Fam α :=
  (V C).powersetCard 2 |>.filter (fun p => Witness C p 1 ∨ Witness C p 2)
noncomputable def U (C : Fam α) := (V C).powersetCard 2 \ near C

lemma edgeV (h : e ∈ C) : e ⊆ V C := by
  intro x hx
  exact mem_biUnion.mpr ⟨e,h,hx⟩
lemma sh : p ∈ shadow C ↔ p.card = 2 ∧ ∃ e ∈ C, p ⊆ e := by
  simp only [shadow, mem_filter, mem_powersetCard]
  exact ⟨fun h => ⟨h.1.2,h.2⟩, fun ⟨hp,e,he,sub⟩ =>
    ⟨⟨sub.trans (edgeV he),hp⟩,e,he,sub⟩⟩
lemma nr : p ∈ near C ↔ Witness C p 1 ∨ Witness C p 2 := by
  simp only [near, mem_filter, mem_powersetCard]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  rcases h with ⟨hp,A,ha,_,_,m⟩ | ⟨hp,A,ha,_,_,m⟩ <;>
    exact ⟨m.trans (monoV ha),hp⟩
lemma nv (h : p ∈ near C) : p ⊆ V C ∧ p.card = 2 :=
  mem_powersetCard.mp (mem_filter.mp h).1
lemma nearMono (h : S ⊆ T) : near S ⊆ near T := by
  intro q hq
  rw [nr] at *
  rcases hq with ⟨hp,A,ha,t,n,m⟩ | ⟨hp,A,ha,t,n,m⟩
  · exact Or.inl ⟨hp,A,ha.trans h,t,n,m⟩
  · exact Or.inr ⟨hp,A,ha.trans h,t,n,m⟩
lemma shadowUnion (S T : Fam α) : shadow (S ∪ T) = shadow S ∪ shadow T := by
  ext q
  simp only [mem_union,sh]
  grind
lemma singleV (e : Finset α) : V {e} = e := by simp [V]
lemma singleT (he : e.card = 3) : Tight {e} := by
  exact ⟨singleton_nonempty _, by simp [singleV, he]⟩
lemma shNear (h : Triple C) : shadow C ⊆ near C := by
  intro q hq
  obtain ⟨hp,e,he,m⟩ := sh.mp hq
  exact nr.mpr (.inl ⟨hp,{e},singleton_subset_iff.mpr he,singleT (h e he),
    card_singleton _, by rwa [singleV]⟩)

lemma tripleSub (a : Adm k G) (h : S ⊆ G) : Triple S :=
  fun e he => a.1 e (h he)
lemma singleShadow (he : e.card = 3) : (shadow {e}).card = 3 := by
  have w : shadow {e} = e.powersetCard 2 := by
    ext p
    simp only [sh,mem_powersetCard,mem_singleton,exists_eq_left]
    exact and_comm
  rw [w,card_powersetCard,he]
  decide
omit [DecidableEq α] in
lemma distinctEdges (d : Disjoint S T) (he : e ∈ S) (hf : f ∈ T) : e ≠ f := by
  intro h
  subst f
  exact disjoint_left.mp d he hf
lemma twoV (e f : Finset α) : V {e,f} = e ∪ f := by simp [V]
lemma diamond (a : Adm k G) (he : e ∈ G) (hf : f ∈ G) (ne : e ≠ f)
    (hk : 2 ≤ k) (hp : p.card = 2) (pe : p ⊆ e) (pf : p ⊆ f) :
    Tight {e,f} := by
  have b : {e,f} ⊆ G := by intro z hz; simp at hz; grind
  have c : ({e,f} : Fam α).card = 2 := by simp [ne]
  have n : ({e,f} : Fam α).Nonempty := by simp
  have l := (a.2 _ b n (by omega)).1
  have u := card_union_add_card_inter e f
  have i := card_le_card (subset_inter pe pf)
  have E := a.1 _ he
  have F := a.1 _ hf
  rw [twoV] at l
  exact ⟨n,by rw [twoV]; omega⟩

-- Two disjoint tight blocks cannot share two distinct incident pairs.
lemma interface (a : Adm k G) (sub : S ∪ T ⊆ G) (sz : (S ∪ T).card ≤ k)
    (s : Tight S) (t : Tight T) (d : Disjoint S T)
    (r : p ∈ near S ∩ near T) :
    Tight (S ∪ T) ∧ V S ∩ V T = p ∧ (near S ∩ near T).card = 1 := by
  obtain ⟨x,y⟩ := mem_inter.mp r
  have m := subset_inter (nv x).1 (nv y).1
  have h := card_le_card m
  have hp := (nv x).2
  rw [card_union_of_disjoint d] at sz
  obtain ⟨u,_,i⟩ := glue a (subset_union_left.trans sub) (subset_union_right.trans sub)
    s t d sz (by omega)
  have eq := eq_of_subset_of_card_le m (by omega)
  have b : near S ∩ near T = {p} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr r)
    intro q hq
    obtain ⟨v,w⟩ := mem_inter.mp hq
    rw [mem_singleton,eq]
    exact eq_of_subset_of_card_le (subset_inter (nv v).1 (nv w).1) (by rw [i,(nv v).2])
  exact ⟨u,eq.symm,by rw [b,card_singleton]⟩

-- A shared shadow creates a new short witness across the interface.
lemma tip (a : Adm k G) (sub : S ∪ T ⊆ G) (sz : (S ∪ T).card ≤ k)
    (d : Disjoint S T) (i : V S ∩ V T = p) (r : p ∈ shadow S ∩ shadow T) :
    (near S ∪ near T).card < (near (S ∪ T)).card := by
  obtain ⟨rs,rt⟩ := mem_inter.mp r
  obtain ⟨hp,e,he,pe⟩ := sh.mp rs
  obtain ⟨_,f,hf,pf⟩ := sh.mp rt
  have E := a.1 e (sub (mem_union_left _ he))
  have F := a.1 f (sub (mem_union_right _ hf))
  obtain ⟨x,xe,xp⟩ := exists_mem_notMem_of_card_lt_card (show p.card < e.card by omega)
  obtain ⟨y,yf,yp⟩ := exists_mem_notMem_of_card_lt_card (show p.card < f.card by omega)
  have xt : x ∉ V T := fun h => xp (i ▸ mem_inter.mpr ⟨edgeV he xe,h⟩)
  have ys : y ∉ V S := fun h => yp (i ▸ mem_inter.mpr ⟨h,edgeV hf yf⟩)
  have xy : x ≠ y := by intro h; subst y; exact xt (edgeV hf yf)
  have ne := distinctEdges d he hf
  have b : {e,f} ⊆ S ∪ T := by intro z hz; simp at hz; grind
  have c : ({e,f} : Fam α).card = 2 := by simp [ne]
  have hk := (card_le_card b).trans sz
  have t := diamond a (sub (mem_union_left _ he)) (sub (mem_union_right _ hf))
    ne (by omega) hp pe pf
  have w : ({x,y} : Finset α) ∈ near (S ∪ T) := by
    apply nr.mpr
    refine Or.inr ⟨by simp [xy],{e,f},b,t,c,?_⟩
    rw [twoV]; intro z hz; simp at hz; grind
  apply card_lt_card
  refine ⟨union_subset (nearMono subset_union_left) (nearMono subset_union_right), ?_⟩
  intro rev
  rcases mem_union.mp (rev w) with l|l
  · exact ys ((nv l).1 (by simp))
  · exact xt ((nv l).1 (by simp))


-- A branch is grown from one triple by adding adjacent triples.
inductive Branch : Fam α → Prop
  | one (e : Finset α) : Branch {e}
  | add {S : Fam α} {e : Finset α} : Branch S → e ∉ S →
      (shadow S ∩ shadow {e}).Nonempty → Branch (S ∪ {e})

lemma shared (a : Adm k G) (sub : S ∪ T ⊆ G) (sz : (S ∪ T).card ≤ k)
    (s : Tight S) (t : Tight T) (d : Disjoint S T)
    (r : (shadow S ∩ shadow T).Nonempty) :
    Tight (S ∪ T) ∧ (shadow (S ∪ T)).card + 1 = (shadow S).card + (shadow T).card ∧
    (near S).card + (near T).card ≤ (near (S ∪ T)).card := by
  obtain ⟨p,hp⟩ := r
  have m := inter_subset_inter (shNear (tripleSub a (subset_union_left.trans sub)))
    (shNear (tripleSub a (subset_union_right.trans sub)))
  obtain ⟨u,i,c⟩ := interface a sub sz s t d (m hp)
  have l := tip a sub sz d i hp
  have lo := card_pos.mpr (show (shadow S ∩ shadow T).Nonempty from ⟨p,hp⟩)
  have hi := card_le_card m
  have eq := card_union_add_card_inter (shadow S) (shadow T)
  have eq' := card_union_add_card_inter (near S) (near T)
  rw [shadowUnion]
  exact ⟨u,by omega,by omega⟩

theorem branchCount (a : Adm k G) (b : Branch C) (h : C ⊆ G) (sz : C.card ≤ k) :
    Tight C ∧ (shadow C).card = 2*C.card + 1 ∧ 3*C.card ≤ (near C).card := by
  induction b with
  | one e =>
    have he := a.1 _ (singleton_subset_iff.mp h)
    have l := card_le_card (shNear (tripleSub a h))
    have c := singleShadow he
    rw [card_singleton]
    exact ⟨singleT he,by omega,by omega⟩
  | @add S e _ he r ih =>
    have d : Disjoint S {e} := by simpa using he
    have h' : {e} ⊆ G := subset_union_right.trans h
    have E := a.1 _ (singleton_subset_iff.mp h')
    obtain ⟨s,sc,nc⟩ := ih (subset_union_left.trans h)
      ((card_le_card subset_union_left).trans sz)
    obtain ⟨u,eq,l⟩ := shared a h sz s (singleT E) d r
    have ec := singleShadow E
    have el := card_le_card (shNear (tripleSub a h'))
    rw [card_union_of_disjoint d,card_singleton]
    exact ⟨u,by omega,by omega⟩

-- Branches of distinct components have disjoint shadows.
inductive Partition : Fam α → ℕ → Prop
  | empty : Partition ∅ 0
  | step {S T : Fam α} {n : ℕ} : Branch S → Partition T n → Disjoint S T →
      Disjoint (shadow S) (shadow T) → Partition (S ∪ T) (n+1)

omit [DecidableEq α] in
lemma largest (P : Fam α → Prop) (h : ∃ S ⊆ C, P S) :
    ∃ S ⊆ C, P S ∧ ∀ T ⊆ C, P T → T.card ≤ S.card := by
  obtain ⟨S,hs,b⟩ := h
  obtain ⟨T,ht,maxi⟩ := exists_max_image (C.powerset.filter P) card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hs,b⟩⟩
  obtain ⟨l,r⟩ := mem_filter.mp ht
  exact ⟨T,mem_powerset.mp l,r,fun U hu u => maxi U (mem_filter.mpr ⟨mem_powerset.mpr hu,u⟩)⟩

lemma partitionExists (C : Fam α) : ∃ n, Partition C n := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with h | ⟨e,he⟩
    · subst C; exact ⟨0,.empty⟩
    obtain ⟨S,hs,b,maxi⟩ := largest (C := C) Branch
      ⟨{e},singleton_subset_iff.mpr he,.one e⟩
    have pos := maxi {e} (singleton_subset_iff.mpr he) (.one e)
    rw [card_singleton] at pos
    have lt : C \ S ⊂ C := by
      refine ⟨sdiff_subset,fun rev => ?_⟩
      have l := card_le_card rev
      have bound := card_le_card hs
      rw [card_sdiff_of_subset hs] at l
      omega
    obtain ⟨n,part⟩ := ih _ lt
    have sep : Disjoint (shadow S) (shadow (C \ S)) := by
      apply disjoint_left.mpr
      intro p hp hq
      obtain ⟨pc,f,hf,pf⟩ := sh.mp hq
      obtain ⟨fc,fs⟩ := mem_sdiff.mp hf
      have r : p ∈ shadow {f} := sh.mpr ⟨pc,f,mem_singleton_self _,pf⟩
      have l := maxi _ (union_subset hs (singleton_subset_iff.mpr fc))
        (.add b fs ⟨p,mem_inter.mpr ⟨hp,r⟩⟩)
      rw [card_union_of_disjoint (show Disjoint S {f} by simpa using fs),card_singleton] at l
      omega
    have p := Partition.step b part (disjoint_left.mpr fun _ x y => (mem_sdiff.mp y).2 x) sep
    rw [union_sdiff_of_subset hs] at p
    exact ⟨_,p⟩

theorem shadowCount (a : Adm k G) {n : ℕ} (b : Partition C n)
    (h : C ⊆ G) (sz : C.card ≤ k) : (shadow C).card = 2*C.card + n := by
  induction b with
  | empty => simp [shadow]
  | step br _ d sep ih =>
    have sc := (branchCount a br (subset_union_left.trans h)
      ((card_le_card subset_union_left).trans sz)).2.1
    have tc := ih (subset_union_right.trans h) ((card_le_card subset_union_right).trans sz)
    rw [shadowUnion,card_union_of_disjoint sep,card_union_of_disjoint d]
    omega


-- Each short witness is itself a branch.
lemma shortBranch (a : Adm k G) (h : C ⊆ G) (t : Tight C)
    (n : C.card = 1 ∨ C.card = 2) : Branch C := by
  rcases n with one|two
  · obtain ⟨e,rfl⟩ := card_eq_one.mp one
    exact .one e
  obtain ⟨e,f,ne,rfl⟩ := card_eq_two.mp two
  have u := t.2
  rw [twoV,two] at u
  have E := a.1 e (h (by simp))
  have F := a.1 f (h (by simp))
  have v := card_union_add_card_inter e f
  obtain ⟨q,l,c⟩ := exists_subset_card_eq (show 2 ≤ (e ∩ f).card by omega)
  have x : q ∈ shadow {e} := sh.mpr ⟨c,e,mem_singleton_self _,l.trans inter_subset_left⟩
  have y : q ∈ shadow {f} := sh.mpr ⟨c,f,mem_singleton_self _,l.trans inter_subset_right⟩
  simpa using Branch.add (.one e) (show f ∉ ({e} : Fam α) by simp [Ne.symm ne])
    ⟨q,mem_inter.mpr ⟨x,y⟩⟩

-- Forest counting invariant with the branch number eliminated via the shadow.
def Packed (C : Fam α) : Prop :=
  Tight C ∧ 5*C.card + 1 ≤ (near C).card + (shadow C).card

lemma packBranch (a : Adm k G) (b : Branch C) (h : C ⊆ G) (sz : C.card ≤ k) :
    Packed C := by
  obtain ⟨t,x,y⟩ := branchCount a b h sz
  exact ⟨t,by omega⟩

lemma packJoin (a : Adm k G) (sub : S ∪ T ⊆ G) (sz : (S ∪ T).card ≤ k)
    (s : Packed S) (t : Packed T) (d : Disjoint S T)
    (r : (near S ∩ near T).Nonempty) : Packed (S ∪ T) := by
  obtain ⟨p,hp⟩ := r
  obtain ⟨u,_,c⟩ := interface a sub sz s.1 t.1 d hp
  have l := s.2
  have m := t.2
  refine ⟨u,?_⟩
  rw [card_union_of_disjoint d]
  by_cases shd : Disjoint (shadow S) (shadow T)
  · have j := card_union_add_card_inter (near S) (near T)
    have b := card_le_card (show near S ∪ near T ⊆ near (S ∪ T) from
      union_subset (nearMono subset_union_left) (nearMono subset_union_right))
    rw [shadowUnion,card_union_of_disjoint shd]
    omega
  · obtain ⟨_,x,y⟩ := shared a sub sz s.1 t.1 d (not_disjoint_iff_nonempty_inter.mp shd)
    omega

lemma noOverlap (a : Adm k G) (h : C ⊆ G) (sz : C.card ≤ k)
    (hs : S ⊆ C) (s : Packed S) (maxi : ∀ T ⊆ C, Packed T → T.card ≤ S.card) :
    Disjoint (near S) (near (C \ S)) := by
  apply disjoint_left.mpr
  intro p hp hq
  have ex : ∃ T ⊆ C \ S, Tight T ∧ (T.card = 1 ∨ T.card = 2) ∧ p ∈ near T := by
    rcases nr.mp hq with ⟨pc,T,ht,t,n,v⟩ | ⟨pc,T,ht,t,n,v⟩
    · exact ⟨T,ht,t,.inl n,nr.mpr (.inl ⟨pc,T,Subset.rfl,t,n,v⟩)⟩
    · exact ⟨T,ht,t,.inr n,nr.mpr (.inr ⟨pc,T,Subset.rfl,t,n,v⟩)⟩
  obtain ⟨T,ht,t,n,r⟩ := ex
  have tc : T ⊆ C := ht.trans sdiff_subset
  have b := shortBranch a (tc.trans h) t n
  have d : Disjoint S T := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (ht y)).2 x
  have sub := union_subset hs tc
  have w := packBranch a b (tc.trans h) ((card_le_card tc).trans sz)
  have l := maxi _ sub (packJoin a (sub.trans h) ((card_le_card sub).trans sz)
    s w d ⟨p,mem_inter.mpr ⟨hp,r⟩⟩)
  rw [card_union_of_disjoint d] at l
  omega

theorem forestSum (a : Adm k G) (h : C ⊆ G) (sz : C.card ≤ k) (ne : C.Nonempty) :
    5*C.card + 1 ≤ (near C).card + (shadow C).card := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    obtain ⟨e,he⟩ := ne
    have sub := singleton_subset_iff.mpr he
    obtain ⟨S,hs,s,maxi⟩ := largest (C := C) Packed
      ⟨{e},sub,packBranch a (.one e) (sub.trans h) ((card_le_card sub).trans sz)⟩
    by_cases eq : S = C
    · subst S; exact s.2
    have pos := card_pos.mpr s.1.1
    have lt : C \ S ⊂ C := by
      refine ⟨sdiff_subset,fun rev => ?_⟩
      have l := card_le_card rev
      have bound := card_le_card hs
      rw [card_sdiff_of_subset hs] at l
      omega
    have rem : (C \ S).Nonempty := by
      rw [← card_pos,card_sdiff_of_subset hs]
      have less := card_lt_card (show S ⊂ C from ⟨hs,fun x => eq (Subset.antisymm hs x)⟩)
      omega
    have b := ih _ lt (sdiff_subset.trans h) ((card_le_card sdiff_subset).trans sz) rem
    have d := noOverlap a h sz hs s maxi
    have sd := Disjoint.mono (shNear (tripleSub a (hs.trans h)))
      (shNear (tripleSub a (show C \ S ⊆ G from sdiff_subset.trans h))) d
    have w := card_le_card (union_subset (nearMono hs)
      (nearMono (show C \ S ⊆ C from sdiff_subset)))
    rw [card_union_of_disjoint d] at w
    have z := shadowUnion S (C \ S)
    rw [union_sdiff_of_subset hs] at z
    rw [z,card_union_of_disjoint sd]
    have l := s.2
    have c := card_le_card hs
    rw [card_sdiff_of_subset hs] at b
    omega

theorem forestCount (a : Adm k G) {n : ℕ} (b : Partition C n)
    (h : C ⊆ G) (sz : C.card ≤ k) (ne : C.Nonempty) :
    3*C.card + 1 ≤ (near C).card + n := by
  have s := shadowCount a b h sz
  have f := forestSum a h sz ne
  omega


theorem shortPairs (a : Adm k G) (h : C ⊆ G) (sz : C.card ≤ k) (ne : C.Nonempty) :
    5*C.card + 1 ≤ 2*(near C).card := by
  obtain ⟨n,b⟩ := partitionExists C
  have x := shadowCount a b h sz
  have y := forestCount a b h sz ne
  have z := card_le_card (shNear (tripleSub a h))
  exact (short82 _ n _ (by omega) y).1

theorem uncovered (a : Adm k G) (h : C ⊆ G) (sz : C.card ≤ k) (t : Tight C) :
    2*(U C).card + 5*C.card + 1 ≤ 2*Nat.choose (C.card + 2) 2 := by
  have sub : near C ⊆ (V C).powersetCard 2 := filter_subset _ _
  have l := card_le_card sub
  have q := shortPairs a h sz t.1
  unfold U
  rw [card_sdiff_of_subset sub,card_powersetCard,t.2]
  rw [card_powersetCard,t.2] at l
  omega

-- Lemma 8.2, in the paper's ambient 12-admissible system.
theorem lemma82 (a : Adm 12 G) (h : C ⊆ G) (t : Tight C) :
    (C.card = 4 → (U C).card ≤ 4) ∧ (C.card = 6 → (U C).card ≤ 12) := by
  constructor
  · intro j
    have b := uncovered a h (by omega) t
    rw [j,show Nat.choose (4+2) 2 = 15 by decide] at b
    omega
  · intro j
    have b := uncovered a h (by omega) t
    rw [j,show Nat.choose (6+2) 2 = 28 by decide] at b
    omega

#print axioms interface
#print axioms tip
#print axioms branchCount
#print axioms partitionExists
#print axioms shadowCount
#print axioms packJoin
#print axioms noOverlap
#print axioms forestSum
#print axioms forestCount
#print axioms shortPairs
#print axioms uncovered
#print axioms lemma82
#check @lemma82
end Block
end BES
end

