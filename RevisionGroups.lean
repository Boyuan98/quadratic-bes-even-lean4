module
public import RevisionRoot
@[expose] public section
/-!
Translate the five-edge extension test in Ten.Model.low back into
the primary and secondary components of Section 7. A short witness
in a four-edge block is tested before choosing the end of a link.
-/
namespace BES.Revision.Sparse
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open BES.Tree BES.Ten BES.Ten.Model
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α}
  {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}
  {U W₀ P₀ I₀ J₀ : Shape} {x y z : Node}
  {t v : Model m L} {Ξ : Finset (Model m L)}

lemma atMostOne (a : Clean L) (s : Box L S i) (odd : i=3 ∨ i=5)
    (x : p ∈ L) (out : p ∉ S) : (p ∩ V S).card < 2 := by
  by_contra! b
  obtain ⟨q,v,c⟩ := exists_subset_card_eq b
  have y : Box L {p} 1 := ⟨singleton_subset_iff.mpr x,singleT (a.a.1 _ x),card_singleton _⟩
  have z := (Box.add a.a y s (disjoint_singleton_left.mpr out) (by omega)
    (mem_powersetCard.mpr ⟨by rw [singleV];exact v.trans inter_subset_left,c⟩)
    (mem_powersetCard.mpr ⟨v.trans inter_subset_right,c⟩)).1
  obtain ⟨d,e⟩ := a.ban _ z.sub z.t
  have := z.c
  omega

/-- A five-edge extension of any tight triple adds an entire
diamond component. Its tip, and no other pair, is inside the triple. -/
theorem describeTwo (a : Clean L) (s : Box L S 3) (b : Box L T 5) (i : S ⊆ T) :
    ∃ B, T = S ∪ B ∧ Dia L B ∧ Disjoint S B ∧ ∃ p ∈ gaps B, p ∈ allP S := by
  let Y := T \ S
  have size : Y.card = 2 := by rw [show Y = T \ S from rfl,card_sdiff_of_subset i,b.c,s.c]
  have vs : (V T \ V S).card = 2 := by
    rw [card_sdiff_of_subset (monoV i),b.t.2,s.t.2,b.c,s.c]
  have ext : ∀ e ∈ Y, V T \ V S ⊆ e := by
    intro e y
    obtain ⟨u,n⟩ := mem_sdiff.mp y
    have sub := sdiff_subset_sdiff (edgeV u) (Subset.refl (V S))
    have h := atMostOne a s (.inl rfl) (b.sub u) n
    have eq : e \ V S = V T \ V S := eq_of_subset_of_card_le sub (by
      rw [vs,card_sdiff,inter_comm,a.a.1 _ (b.sub u)]
      omega)
    rw [← eq]
    exact sdiff_subset
  have sy : Y ⊆ L := sdiff_subset.trans b.sub
  have yt : Tight Y := by
    obtain ⟨u,v,n,eq⟩ := card_eq_two.mp size
    have l : u ∈ Y := by rw [eq];simp
    have r : v ∈ Y := by rw [eq];simp
    rw [eq]
    exact diamond a.a (sy l) (sy r) n (by decide) vs (ext u l) (ext v r)
  have no : ∀ p ∈ shadow Y, ¬ p ⊆ V S := by
    intro p y z
    obtain ⟨c,u,v,w⟩ := sh.mp y
    have l := atMostOne a s (.inl rfl) (sy v) (mem_sdiff.mp v).2
    have := card_le_card (subset_inter w z)
    omega
  have closed : Closed L Y := by
    rintro e x ⟨p,z⟩
    obtain ⟨u,v⟩ := mem_inter.mp z
    obtain ⟨pc,g,k,r⟩ := sh.mp v
    have eq := mem_singleton.mp k
    subst g
    have out : e ∉ S := fun y => no p u (r.trans (edgeV y))
    refine mem_sdiff.mpr ⟨?_,out⟩
    by_contra o
    have l := atMostOne a b (.inr rfl) x o
    obtain ⟨_,z,t,j⟩ := sh.mp u
    have := card_le_card (subset_inter r (j.trans (edgeV (mem_sdiff.mp t).1)))
    omega
  have eq : S ∪ Y = T := union_sdiff_of_subset i
  have pc : (V S ∩ V Y).card = 2 := by
    have w := counts S Y
    rw [eq,b.t.2,s.t.2,yt.2,b.c,s.c,size] at w
    omega
  exact ⟨Y,eq.symm,⟨⟨sy,shortBranch a.a sy yt (.inr size),closed⟩,size⟩,
    disjoint_sdiff_self_right,_,mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,pc⟩,
    fun y => no _ y inter_subset_left⟩,mem_powersetCard.mpr ⟨inter_subset_left,pc⟩⟩

theorem extensionDiamond (a : Clean L) (s : Box L S 3) (e : Ext L S 5) :
    ∃ B, Dia L B ∧ Disjoint S B ∧ ∃ p ∈ gaps B, p ∈ allP S := by
  obtain ⟨T,b,i⟩ := e
  obtain ⟨B,_,k⟩ := describeTwo a s b i
  exact ⟨B,k⟩

lemma lockOrRoot (a : Clean L) (g : First L R D)
    (u : p ∈ allP (R ∪ D)) (out : p ∉ allP D) :
    p ∈ shadow R ∨ p ∈ locks (R ∪ D) := by
  by_cases shR : p ∈ shadow R
  · exact .inl shR
  refine .inr (notNearLock a.a (firstBox a g).1 u ?_)
  intro n
  rcases nr.mp n with y|y
  · have z := (shOne (restricted a.a (firstBox a g).1.sub)).mpr y
    rw [shadowUnion] at z
    exact out (filter_subset _ _ ((mem_union.mp z).resolve_left shR))
  obtain ⟨B,b,t⟩ := getBox y
  have k := b.sub.trans (firstBox a g).1.sub
  have conn := shortBranch a.a k b.t (.inr b.c)
  suffices B ⊆ D from out (allMono this t)
  intro e x
  rcases mem_union.mp (b.sub x) with m|m
  · obtain ⟨p₀,w⟩ := selfMeet a.a (singleton_subset_iff.mpr (k x)) (singleton_nonempty _)
    have sub := absorb g.1.1.closed conn k (show (shadow R ∩ shadow B).Nonempty from
      ⟨_,mem_inter.mpr ⟨shadowMono (singleton_subset_iff.mpr m) w,shadowMono (singleton_subset_iff.mpr x) w⟩⟩)
    have := card_le_card sub
    rw [b.c,g.1.2] at this
    omega
  exact m

/-- The test actually used in the original proof is equivalent to
there being a different primary at this root or a secondary at D. -/
theorem extensionIff (a : Clean L) (g : First L R D) :
    Ext L (R ∪ D) 5 ↔
    (∃ B, First L R B ∧ B ≠ D) ∨
      (∃ B, Dia L B ∧ ∃ p ∈ gaps B, p ∈ locks (R ∪ D)) := by
  have s := (firstBox a g).1
  constructor
  · intro e
    obtain ⟨B,b,d,p,k,y⟩ := extensionDiamond a s e
    have ne : B ≠ D := by
      rintro rfl
      obtain ⟨e,u⟩ := (diaBox a b).t.1
      exact disjoint_left.mp d (mem_union_right _ u) u
    have out : p ∉ allP D := by
      intro x
      have z := (Box.add a.a (diaBox a b) (diaBox a g.2.1)
        (apart a.a b.1 g.2.1.1 ne) (by decide) (mem_sdiff.mp k).1 x).1
      exact (a.ban _ z.sub z.t).1 z.c
    rcases lockOrRoot a g y out with w|w
    · exact .inl ⟨B,⟨g.1,b,p,k,w⟩,ne⟩
    exact .inr ⟨B,b,p,k,w⟩
  rintro (⟨B,b,n⟩|⟨B,b,p,k,y⟩)
  · have dis : Disjoint (R ∪ D) B := disjoint_union_left.mpr
      ⟨apart a.a g.1.1 b.2.1.1 (by intro eq;have := g.1.2;rw [eq,b.2.1.2] at this;contradiction),
      apart a.a g.2.1.1 b.2.1.1 n.symm⟩
    obtain ⟨p,k,u⟩ := b.2.2
    exact ⟨_,(Box.add a.a s (diaBox a b.2.1) dis (by decide)
      (allMono subset_union_left (show p ∈ allP R from (mem_filter.mp u).1)) (mem_sdiff.mp k).1).1,
      subset_union_left⟩
  obtain ⟨W,_,_,_,z⟩ := nearExt a s y (nr.mpr (.inr ((diaBox a b).wit (mem_sdiff.mp k).1)))
  exact ⟨_,z,subset_union_left⟩

theorem completePrimaries (c : coherent Ξ) (e : Ξ.card = (prim L).card) :
    Ξ.image (fun t => t.D) = prim L := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro B h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨branchMem.mpr t.first.2.1.1,_,t.first⟩
  rw [card_image_of_injOn c,e]

theorem whenExtra (a : Clean L) :
    (extra Ξ R).card = 1 ↔ ∃ t ∈ Ξ, t.R = R ∧ t.Big ∧ ∃ B, First L R B ∧ B ≠ t.D := by
  constructor
  · intro e
    obtain ⟨p,y⟩ := card_pos.mp (show 0 < (extra Ξ R).card by omega)
    obtain ⟨_,t,x,rfl,B,c,_⟩ := mem_filter.mp (extraSub y)
    exact ⟨t,x,rfl,c.big,B,c.b,c.ne⟩
  rintro ⟨t,x,rfl,b,B,k,n⟩
  have h := card_pos.mpr (chooseExtra a x (show t.Cross B from ⟨k,n,b⟩))
  rw [extraCount] at h ⊢
  split_ifs at * <;> omega

/-- A lock is never witnessed by a proper tight subset. -/
lemma offProper (f : Box L F i) (b : Box L S j) (sub : S ⊆ F) (lt : j < i)
    (x : p ∈ locks F) : p ∉ allP S := by
  intro v
  have z := (mem_filter.mp x).2 _ sub b.t (mem_powersetCard.mp v).1
  have y := card_le_card z
  rw [b.c,f.c] at y
  omega

/-- These are exactly the two gaps au and av in Section 7. -/
theorem twoGaps (a : Clean L) (g : First L R D) :
    locks (R ∪ D) = allP (R ∪ D) \ (allP R ∪ allP D) ∧ (locks (R ∪ D)).card = 2 := by
  have s := (firstBox a g).1
  refine ⟨?_,(firstBox a g).2⟩
  ext p
  constructor
  · intro z
    exact mem_sdiff.mpr ⟨lock z,fun w => (mem_union.mp w).elim
      (offProper s (rootBox a g.1) subset_union_left (by decide) z)
      (offProper s (diaBox a g.2.1) subset_union_right (by decide) z)⟩
  intro z
  obtain ⟨k,u⟩ := mem_sdiff.mp z
  exact (lockOrRoot a g k (fun d => u (mem_union_right _ d))).resolve_left
    (fun h => u (mem_union_left _ (mem_filter.mp h).1))

lemma betweenSize (s : Box L S i) (b : Box L B j) (f : Box L (S ∪ B) k) :
    (allP (S ∪ B) \ (allP S ∪ allP B)).card + (i+2).choose 2 + (j+2).choose 2 =
      (k+2).choose 2 + (i+j+2-k).choose 2 := by
  have w := counts S B
  rw [s.t.2,b.t.2,f.t.2,s.c,b.c,f.c] at w
  have eq : allP S ∩ allP B = (V S ∩ V B).powersetCard 2 := by
    ext p
    simp only [allP,mem_inter,mem_powersetCard,subset_inter_iff]
    tauto
  have y := card_union_add_card_inter (allP S) (allP B)
  rw [eq,card_powersetCard,show (V S ∩ V B).card = i+j+2-k by omega,s.count,b.count] at y
  rw [card_sdiff_of_subset (union_subset (allMono subset_union_left) (allMono subset_union_right)),f.count]
  have z := card_le_card (union_subset (allMono (show S ⊆ S ∪ B from subset_union_left))
    (allMono (show B ⊆ S ∪ B from subset_union_right)))
  rw [f.count] at z
  omega

/-- Each secondary supplies precisely six pairs joining its two new
vertices to the other three vertices on the primary side. -/
theorem sixFromSecondary (a : Clean L) (s : Box L S 3) (b : Dia L B)
    (d : Disjoint S B) (x : p ∈ locks S) (y : p ∈ gaps B) :
    locks (S ∪ B) = allP (S ∪ B) \ (allP S ∪ allP B) ∧ (locks (S ∪ B)).card = 6 := by
  have z := diaBox a b
  have v := tipLocks b y
  have f := (Box.add a.a s z d (by decide) (lock x) (lock v)).1
  have eq : locks (S ∪ B) = allP (S ∪ B) \ (allP S ∪ allP B) := by
    ext q
    constructor
    · intro t
      exact mem_sdiff.mpr ⟨lock t,fun u => (mem_union.mp u).elim
        (offProper f s subset_union_left (by decide) t)
        (offProper f z subset_union_right (by decide) t)⟩
    intro t
    obtain ⟨k,u⟩ := mem_sdiff.mp t
    exact joinLock a s z d (by decide) x v k (fun o => u (mem_union_left _ o))
      (fun o => u (mem_union_right _ o))
  refine ⟨eq,?_⟩
  have c := betweenSize s z f
  rw [← eq] at c
  norm_num [Nat.choose] at c
  omega

/-- The four cross pairs are exactly the pairs of the five-edge
union that do not lie on either of its three-edge sides. -/
theorem fourBetween (a : Clean L) (s : Box L S 3) (b : Box L B 3)
    (f : Box L (S ∪ B) 5) :
    locks (S ∪ B) = allP (S ∪ B) \ (allP S ∪ allP B) ∧ (locks (S ∪ B)).card = 4 := by
  have ne : S ≠ B := by
    intro e
    have z := f.c
    rw [e,union_idempotent,b.c] at z
    contradiction
  have sub : locks (S ∪ B) ⊆ allP (S ∪ B) \ (allP S ∪ allP B) := by
    intro p x
    exact mem_sdiff.mpr ⟨lock x,fun u => (mem_union.mp u).elim
      (offProper f s subset_union_left (by decide) x)
      (offProper f b subset_union_right (by decide) x)⟩
  have low := twoLocks a f (center s subset_union_left) (center b subset_union_right) ne
  have c := betweenSize s b f
  norm_num [Nat.choose] at c
  have := card_le_card sub
  exact ⟨eq_of_subset_of_card_le sub (by omega),by omega⟩

theorem extraGeometry (a : Clean L) (z : p ∈ extra Ξ R) :
    ∃ D B, First L R D ∧ First L R B ∧ B ≠ D ∧
      p ∈ allP (R ∪ D ∪ B) \ (allP (R ∪ D) ∪ allP (R ∪ B)) := by
  obtain ⟨_,t,_,rfl,B,c,x⟩ := mem_filter.mp (extraSub z)
  have eq : (t.R ∪ t.D) ∪ (t.R ∪ B) = t.mix B := by
    unfold mix;ext;simp;tauto
  have y := fourBetween a (firstBox a t.first).1 (firstBox a c.b).1
    (by rw [eq];exact (c.five a).1)
  rw [eq] at y
  rw [y.1] at x
  exact ⟨_,_,t.first,c.b,c.ne,x⟩

/-- Amount left at p. Own means in a four-edge block but no six-edge
block. Fast means inside the two-shadow of some four-edge block. -/
def linkPart (C E : Finset (Fam α)) (p q : Finset α) (r : ℕ) : ℕ :=
  if Own C E p then
    if Own C E q then (if fast C p then 0 else r) + (if fast C q then r else 0)
    else 0
  else if Own C E q then 2*r else r

theorem ruleBoth (C E : Finset (Fam α)) (eq : locks S = {p,q}) (ne : p ≠ q) :
    splitPay C E S p = linkPart C E p q 14 ∧ split75 C E S p = linkPart C E p q 75 := by
  have h : ∃ r ∈ locks S, p ≠ r := ⟨q,by simp [eq],ne⟩
  have uniq : ∀ r ∈ locks S, p ≠ r → r = q := by simp [eq]
  rw [splitEq C E eq ne,split75,dite_eq_left h,uniq _ h.choose_spec.1 h.choose_spec.2]
  by_cases hp : Own C E p <;> by_cases hq : Own C E q <;>
    by_cases xp : fast C p <;> by_cases xq : fast C q <;>
    norm_num [linkPart,send,send75,hp,hq,xp,xq]

end
end BES.Revision.Sparse
end
