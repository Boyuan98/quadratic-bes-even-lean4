module
public import Chains
public import Reserve
@[expose] public section
open Finset
namespace BES.TypeA
open Finset Block Chains Reserve Incidence
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
variable {G S T W F : Fam α} {k : ℕ} {p q : Finset α} {I : Finset ι}

-- A multigraph is a family of labelled two-point sets.
def Core (I : Finset ι) (M : ι → Fam α) : Prop :=
  ∀ i ∈ I, ∀ p ∈ M i, ∃ j ∈ I, j ≠ i ∧ p ∈ M j
def Forest (I : Finset ι) (M : ι → Fam α) : Prop :=
  ∀ J ⊆ I, J.Nonempty → ¬ Core J M

variable {M : ι → Fam α}
theorem forestCard (h : Forest I M) (V : Fam α) (sub : ∀ i ∈ I, M i ⊆ V) :
    I.card ≤ V.card := by
  induction I using Finset.strongInductionOn generalizing V with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|ne
    · simp
    have l := h I Subset.rfl ne
    unfold Core at l
    push Not at l
    obtain ⟨i,hi,p,hp,only⟩ := l
    have f : Forest (I.erase i) M := fun J u => h J (u.trans (erase_subset _ _))
    have b : ∀ j ∈ I.erase i, M j ⊆ V.erase p := by
      intro j hj q hq
      obtain ⟨d,m⟩ := mem_erase.mp hj
      exact mem_erase.mpr ⟨fun e => only j m d (e ▸ hq),sub j m hq⟩
    have c := ih _ (erase_ssubset hi) f _ b
    rw [card_erase_of_mem hi,card_erase_of_mem (sub i hi hp)] at c
    have pos := card_pos.mpr (show V.Nonempty from ⟨p,sub i hi hp⟩)
    omega

omit [DecidableEq ι]
structure Data (G : Fam α) (I : Finset ι) (R M W : ι → Fam α) (P : ι → Finset α) : Prop where
  card : ∀ i ∈ I, (R i).card = 3
  inj : ∀ i ∈ I, ∀ j ∈ I, R i ⊆ R j → i = j
  pair : ∀ i ∈ I, (M i).card = 2
  piece : ∀ i ∈ I, ∀ p ∈ M i, ∀ q ∈ M i, p ≠ q → Piece G (R i) (R i) p q
  reserve : ∀ i ∈ I, Attached G (R i) (R i) (W i) (P i)
  covered : ∀ i ∈ I, P i ∈ shadow (R i)

variable {R Ws : ι → Fam α} {P : ι → Finset α} {J : Finset ι}
variable {i : ι} {xs : History α} {x : Finset α}
lemma two (c : (M i).card = 2) (p : Finset α) : ∃ q ∈ M i, p ≠ q := by
  obtain ⟨r,s,ne,e⟩ := card_eq_two.mp c
  rw [e]
  by_cases h : p = r
  · exact ⟨s,by simp,by rwa [h]⟩
  · exact ⟨r,by simp,h⟩

-- A mark forcing the entire three-edge piece cannot be a shadow pair inside it.
lemma notCovered (a : Adm k G) (t : Piece G F F p q) : q ∉ shadow F := by
  intro h
  obtain ⟨_,e,he,m⟩ := sh.mp h
  have s := t.last {e} (singleton_subset_iff.mpr he) (singleT (a.1 e (t.sub he)))
    (by rwa [singleV])
  have c := card_le_card s
  rw [card_singleton] at c
  have l := t.size
  omega

lemma shadowApart (a : Adm k G) (t : Piece G F F p q) (u : Piece G T T q x)
    (d : Disjoint F T) (bound : F.card + T.card ≤ k) :
    Disjoint (shadow F) (shadow T) := by
  have m := subset_inter t.qin u.pin
  have i := card_le_card m
  have pc := t.right
  obtain ⟨_,_,c⟩ := glue a t.sub u.sub t.tight u.tight d bound (by omega)
  apply disjoint_left.mpr
  intro r h g
  have s := nv (shNear (tripleSub a t.sub) h)
  have l := nv (shNear (tripleSub a u.sub) g)
  have eq := eq_of_subset_of_card_le (subset_inter s.1 l.1) (by rw [c,s.2])
  have z := eq_of_subset_of_card_le m (by omega)
  exact notCovered a t ((eq.trans z.symm) ▸ h)

-- Arbitrary nonbacktracking segment based at i. For n>=2 retain its first two labels.
theorem segment (a : Adm k G) (b : Data G I R M Ws P) (sub : J ⊆ I) (core : Core J M)
    (hi : i ∈ J) {n : ℕ} (pos : 1 ≤ n) (bound : 3*n ≤ k) :
    ∃ xs S x p j, Trail G xs S x p (R j) ∧ total xs = 3*n ∧
      (R i,R i) ∈ xs ∧ (∀ z ∈ xs, ∃ u ∈ J, z = (R u,R u)) ∧ j ∈ J ∧ p ∈ M j ∧
      (2 ≤ n → ∃ u ∈ J, (R u,R u) ∈ xs ∧ Disjoint (shadow (R i)) (shadow (R u))) := by
  induction n,pos using Nat.le_induction with
  | base =>
    obtain ⟨p,q,ne,e⟩ := card_eq_two.mp (b.pair i (sub hi))
    have l : p ∈ M i := by simp [e]
    have r : q ∈ M i := by simp [e]
    have t := b.piece i (sub hi) p l q r ne
    refine ⟨[(R i,R i)],R i,p,q,i,.one t,by simp [total,b.card i (sub hi)],by simp,
      ?_,hi,r,by omega⟩
    exact fun z hz => ⟨i,hi,List.mem_singleton.mp hz⟩
  | succ n hn ih =>
    obtain ⟨ys,S,x,p,j,h,c,m,v,hj,y,second⟩ := ih (by omega)
    have prev := lemma54 a h (by omega)
    obtain ⟨u,hu,ne,z⟩ := core j hj p y
    obtain ⟨q,hq,diff⟩ := two (b.pair u (sub hu)) p
    have f := b.piece u (sub hu) p z q hq diff
    have fresh : ∀ w ∈ ys, ¬ R u ⊆ w.1 ∧ ¬ w.2 ⊆ R u := by
      intro w hw
      obtain ⟨l,hl,rfl⟩ := v w hw
      have out : u ≠ l := by
        intro eq
        subst l
        have inside : R u ⊆ S := prev.members _ hw
        have hju := prev.force _ inside f.tight f.pin
        exact ne (b.inj j (sub hj) u (sub hu) hju).symm
      exact ⟨fun s => out (b.inj u (sub hu) l (sub hl) s),
        fun s => out (b.inj l (sub hl) u (sub hu) s).symm⟩
    have seq := Trail.add h f fresh
    have size : total ((R u,R u)::ys) = 3*(n+1) := by
      have e : total ((R u,R u)::ys) = (R u).card + total ys := by simp [total]
      rw [e,b.card u (sub hu),c]; omega
    refine ⟨_,_,_,_,u,seq,size,List.mem_cons_of_mem _ m,?_,hu,hq,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|old
      · exact ⟨u,hu,rfl⟩
      · exact v _ old
    · intro _
      by_cases l : 2 ≤ n
      · obtain ⟨r,hr,g,w⟩ := second l
        exact ⟨r,hr,List.mem_cons_of_mem _ g,w⟩
      have eq : R i = R j := by
        have eqi : R i = S := eq_of_subset_of_card_le (prev.members _ m)
          (by rw [prev.count,c,b.card i (sub hi)]; omega)
        have eqj := eq_of_subset_of_card_le prev.core
          (by rw [prev.count,c,b.card j (sub hj)]; omega)
        exact eqi.trans eqj.symm
      have ij := b.inj i (sub hi) j (sub hj) eq.subset
      subst j
      obtain ⟨w,hw,nw⟩ := two (b.pair i (sub hi)) p
      have g := b.piece i (sub hi) w hw p y nw.symm
      have dis := (List.pairwise_cons.mp (lemma54 a seq (by omega)).separated).1 _ m
      exact ⟨u,hu,by simp,shadowApart a g f dis.symm
        (by rw [b.card i (sub hi),b.card u (sub hu)]; omega)⟩


lemma outside (a : Adm k G) (b : Data G I R M Ws P) (res : Result k G xs S x p T)
    (hi : i ∈ I) (m : (R i,R i) ∈ xs) (bound : S.card + (Ws i).card ≤ k) :
    Disjoint S (Ws i) ∧ P i ⊆ V S ∧ P i ⊆ V (Ws i) := by
  have w := b.reserve i hi
  have inc : R i ⊆ S := res.members _ m
  have sub := union_subset (inc.trans res.sub) w.sub
  have lower : R i ⊆ S ∩ (R i ∪ Ws i) := subset_inter inc subset_union_left
  have pos : (R i).Nonempty := card_pos.mp (by rw [b.card i hi]; decide)
  have size : (S ∪ (R i ∪ Ws i)).card ≤ k := by
    rw [← union_assoc,union_eq_left.mpr inc]
    exact (card_union_le _ _).trans bound
  have it := (uncross a res.sub sub res.tight w.full (pos.mono lower) size).1
  have eq : S ∩ (R i ∪ Ws i) ⊆ R i := by
    rcases res.across _ inter_subset_left it with ⟨z,hz,s⟩|⟨_,_,_,_,_,_,_,_,large⟩
    · by_cases e : z = (R i,R i)
      · subst z; exact s
      have : Std.Symm (fun u v : Fam α × Fam α => Disjoint u.1 v.1) := ⟨fun _ _ h => h.symm⟩
      have r : Disjoint (R i) z.1 := res.separated.forall m hz (Ne.symm e)
      obtain ⟨e,he⟩ := pos
      exact (disjoint_left.mp r he (s (lower he))).elim
    · have c := card_le_card (show S ∩ (R i ∪ Ws i) ⊆ R i ∪ Ws i from inter_subset_right)
      have u := card_union_le (R i) (Ws i)
      have y := w.shape
      have r := b.card i hi
      omega
  refine ⟨disjoint_left.mpr ?_,w.onKernel.trans (monoV inc),?_⟩
  · intro e he h
    exact disjoint_left.mp w.sep (eq (mem_inter.mpr ⟨he,mem_union_right _ h⟩)) h
  · rw [← w.meets]; exact inter_subset_left

lemma reserveSize (b : Data G I R M Ws P) (hi : i ∈ I) :
    (Ws i).card = 1 ∨ (Ws i).card = 2 := (b.reserve i hi).shape.imp And.left And.left

lemma arithmetic (hk : 8 ≤ k) (ne : J.Nonempty) (b : Data G I R M Ws P) (sub : J ⊆ I) :
    ∃ i ∈ J, ∃ n : ℕ, 2 ≤ n ∧ (3*n = k ∨ 3*n + (Ws i).card = k ∨
      ∀ j ∈ J, 3*n + (Ws i).card + (Ws j).card = k) := by
  obtain ⟨i,hi⟩ := ne
  by_cases m : k % 3 = 0
  · exact ⟨i,hi,k/3,by omega,.inl (by omega)⟩
  by_cases r : k % 3 = 1
  · by_cases e : ∃ j ∈ J, (Ws j).card = 1
    · obtain ⟨j,hj,c⟩ := e
      exact ⟨j,hj,k/3,by omega,.inr (.inl (by omega))⟩
    push Not at e
    have x := reserveSize b (sub hi)
    have y := e i hi
    refine ⟨i,hi,k/3-1,by omega,.inr (.inr ?_)⟩
    intro j hj
    have u := reserveSize b (sub hj)
    have v := e j hj
    omega
  by_cases e : ∃ j ∈ J, (Ws j).card = 2
  · obtain ⟨j,hj,c⟩ := e
    exact ⟨j,hj,k/3,by omega,.inr (.inl (by omega))⟩
  push Not at e
  have x := reserveSize b (sub hi)
  have y := e i hi
  refine ⟨i,hi,k/3,by omega,.inr (.inr ?_)⟩
  intro j hj
  have u := reserveSize b (sub hj)
  have v := e j hj
  omega

theorem lemma55 (a : Adm k G) (hk : 8 ≤ k) (b : Data G I R M Ws P) : Forest I M := by
  intro J sub non core
  obtain ⟨i,hi,n,pos,sums⟩ := arithmetic hk non b sub
  have bound : 3*n ≤ k := by
    rcases sums with z|z|z
    · exact z.le
    · omega
    · have := z i hi; omega
  obtain ⟨ys,S,x,p,j,seq,c,m,_,_,_,second⟩ :=
    segment a b sub core hi (n := n) (by omega) bound
  have res := lemma54 a seq (by omega)
  have lt := res.small
  have sc := res.count
  obtain ⟨u,hu,g,apart⟩ := second pos
  have sum : 3*n + (Ws i).card = k ∨ 3*n + (Ws i).card + (Ws u).card = k := by
    rcases sums with z|z|z
    · omega
    · exact .inl z
    · exact .inr (z u hu)
  obtain ⟨di,pi',piw⟩ := outside a b res (sub hi) m (by omega)
  have wi := b.reserve i (sub hi)
  have meet := card_le_card (subset_inter pi' piw)
  have pc := wi.pc
  obtain ⟨t,l,_⟩ := glue a res.sub wi.sub res.tight wi.tight di (by omega) (by omega)
  obtain ⟨du,pu',puw⟩ := outside a b res (sub hu) g (by omega)
  have wu := b.reserve u (sub hu)
  have ne : P i ≠ P u := by
    intro e
    exact disjoint_left.mp apart (b.covered i (sub hi)) (e.symm ▸ b.covered u (sub hu))
  have sep := separate a res.sub wi.sub wu.sub res.tight wi.tight wu.tight di du
    (by omega) pc wu.pc ne piw pi' puw pu'
  have d := disjoint_union_left.mpr ⟨du,sep⟩
  have v := card_le_card (subset_inter (pu'.trans (monoV (show S ⊆ S ∪ Ws i from subset_union_left))) puw)
  have uc := wu.pc
  have h := card_union_of_disjoint di
  have z := (glue a (union_subset res.sub wi.sub) wu.sub t wu.tight d (by omega) (by omega)).2.1
  omega
#print axioms segment
#print axioms lemma55
end BES.TypeA
end
@[expose] public section

namespace BES.TypeA
open Finset Block Chains Reserve Incidence
variable {α : Type} [DecidableEq α] {G B D X Y F : Fam α} {k : ℕ} {p q : Finset α}
noncomputable def gaps (F : Fam α) := (V F).powersetCard 2 \ shadow F

lemma coverX (l : Link G B D X Y p) (c : X.card = 1) : p ∈ shadow X := by
  obtain ⟨e,rfl⟩ := card_eq_one.mp c
  have h := l.px
  rw [singleV] at h
  exact sh.mpr ⟨l.pc,e,mem_singleton_self _,h⟩

lemma gapInfo (a : Adm k G) (hk : 8 ≤ k) (l : Link G B D X Y p) (c : X.card = 1) :
    (X ∪ Y).card = 3 ∧ (gaps (X ∪ Y)).card = 2 ∧
    ∀ q ∈ gaps (X ∪ Y), Forces (X ∪ Y) q (X ∪ Y) := by
  have ap := apart a l.b l.d l.ne
  have dis := Disjoint.mono l.x l.y ap
  have u := l.x.trans l.b.sub
  have v := l.y.trans l.d.sub
  obtain ⟨sub,t,_⟩ := kernel a hk l
  have count : (X ∪ Y).card = 3 := by rw [card_union_of_disjoint dis,c,l.dy]
  have sy := (branchCount a (shortBranch a v l.ty (.inr l.dy)) v (by rw [l.dy];omega)).2.1
  have sx := (branchCount a (shortBranch a u l.tx (.inl c)) u (by omega)).2.1
  have sep : Disjoint (shadow X) (shadow Y) := disjoint_left.mpr fun _ i j =>
    l.ne (unique l.b l.d (shadowMono l.x i) (shadowMono l.y j))
  have gc : ∀ Z : Fam α, (gaps Z).card = (V Z).card.choose 2 - (shadow Z).card := by
    intro Z
    have ss : shadow Z ⊆ (V Z).powersetCard 2 := filter_subset _ _
    unfold gaps
    rw [card_sdiff_of_subset ss,card_powersetCard]
  have one : (gaps Y).card = 1 := by
    rw [gc,l.ty.2,sy,l.dy]; decide
  have tip : p ∈ gaps Y := mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨l.py,l.pc⟩,l.tip⟩
  refine ⟨count,?_,?_⟩
  · rw [gc,t.2,count,shadowUnion,card_union_of_disjoint sep,sx,sy,c,l.dy]; decide
  intro r hr A h ht m
  by_contra bad
  have lt := card_lt_card (show A ⊂ X ∪ Y from ⟨h,bad⟩)
  have pos := card_pos.mpr ht.1
  have br := shortBranch a (h.trans sub) ht (by omega)
  obtain ⟨e,he⟩ := ht.1
  obtain ⟨s,z⟩ := mem_sdiff.mp hr
  have rc := (mem_powersetCard.mp s).2
  rcases mem_union.mp (h he) with ex|ey
  · obtain ⟨w,hw⟩ := selfMeet a (singleton_subset_iff.mpr (u ex)) (singleton_nonempty e)
    have ab := absorb l.b.closed br (h.trans sub) ⟨w,mem_inter.mpr
      ⟨shadowMono (singleton_subset_iff.mpr (l.x ex)) hw,shadowMono (singleton_subset_iff.mpr he) hw⟩⟩
    have ax : A ⊆ X := fun _ ha => (mem_union.mp (h ha)).resolve_right
      (fun hy => disjoint_left.mp ap (ab ha) (l.y hy))
    obtain ⟨f,rfl⟩ := card_eq_one.mp c
    have rsub := m.trans (monoV ax)
    rw [singleV] at rsub
    exact z (sh.mpr ⟨rc,f,by simp,rsub⟩)
  · obtain ⟨w,hw⟩ := selfMeet a (singleton_subset_iff.mpr (v ey)) (singleton_nonempty e)
    have ad := absorb l.d.closed br (h.trans sub) ⟨w,mem_inter.mpr
      ⟨shadowMono (singleton_subset_iff.mpr (l.y ey)) hw,shadowMono (singleton_subset_iff.mpr he) hw⟩⟩
    have ay : A ⊆ Y := fun _ ha => (mem_union.mp (h ha)).resolve_left
      (fun hx => disjoint_left.mp ap (l.x hx) (ad ha))
    have rg : r ∈ gaps Y := mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨m.trans (monoV ay),rc⟩,
      fun h' => z (shadowMono subset_union_right h')⟩
    have eq := card_le_one.mp one.le r rg p tip
    subst r
    exact z (shadowMono subset_union_left (coverX l c))

def Qualifies (G F : Fam α) : Prop :=
  ∃ B D X Y p E, Link G B D X Y p ∧ X.card = 1 ∧ F = X ∪ Y ∧
    (allPairs G).Reachable (.inl B) (.inl E) ∧ E ≠ B ∧ E ≠ D ∧ Disjoint (gaps F) (shadow G)

theorem paper55 (a : Adm k G) (hk : 8 ≤ k) (I : Finset (Fam α))
    (h : ∀ F ∈ I, Qualifies G F) :
    Forest I gaps ∧ I.card + (shadow G).card ≤ (V G).card.choose 2 := by
  have prep : ∀ F ∈ I, ∃ W q, Attached G F F W q ∧ q ∈ shadow F := by
    intro F hf
    obtain ⟨B,D,X,Y,p,E,l,c,rfl,r,u,v,_⟩ := h F hf
    obtain ⟨W,q,w,z⟩ := lemma53 a hk l r u v (.inl rfl)
    exact ⟨W,q,w,z.resolve_right (fun s => by have := s.2.1;omega)⟩
  choose! Ws P att cov using prep
  have card : ∀ F ∈ I, F.card = 3 := by
    intro F hf
    obtain ⟨B,D,X,Y,p,E,l,c,rfl,_⟩ := h F hf
    exact (gapInfo a hk l c).1
  have data : Data G I id gaps Ws P := by
    refine ⟨card,?_,?_,?_,att,cov⟩
    · exact fun i hi j hj s => eq_of_subset_of_card_le s (by rw [card j hj,card i hi])
    · intro F hf
      obtain ⟨B,D,X,Y,p,E,l,c,rfl,_⟩ := h F hf
      exact (gapInfo a hk l c).2.1
    · intro F hf q hq r hr ne
      obtain ⟨B,D,X,Y,p,E,l,c,rfl,_⟩ := h F hf
      obtain ⟨sub,t,_⟩ := kernel a hk l
      obtain ⟨co,_,force⟩ := gapInfo a hk l c
      have x := mem_powersetCard.mp (mem_sdiff.mp hq).1
      have y := mem_powersetCard.mp (mem_sdiff.mp hr).1
      exact ⟨sub,t,Subset.rfl,t,.inl co,x.2,y.2,ne,x.1,y.1,force q hq,force r hr⟩
  have f := lemma55 a hk data
  refine ⟨f,?_⟩
  have inc : ∀ F ∈ I, gaps F ⊆ gaps G := by
    intro F hf q hq
    obtain ⟨B,D,X,Y,p,E,l,c,rfl,_,_,_,d⟩ := h F hf
    have x := mem_powersetCard.mp (mem_sdiff.mp hq).1
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨x.1.trans (monoV (kernel a hk l).1),x.2⟩,disjoint_left.mp d hq⟩
  have b := forestCard f _ inc
  have ss : shadow G ⊆ (V G).powersetCard 2 := filter_subset _ _
  have u := card_sdiff_add_card_eq_card ss
  rw [card_powersetCard] at u
  unfold gaps at b
  omega
#print axioms paper55
end BES.TypeA
end
