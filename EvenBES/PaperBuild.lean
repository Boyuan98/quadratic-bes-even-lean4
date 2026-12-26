module
public import PaperRec
public import PaperLoss
@[expose] public section
namespace BES.Construct
open Finset BES.Tree
open scoped Classical
noncomputable section
variable {I J B S : Shape} {p q : Node} {i j l n m k : ℕ}

lemma sys_mono (s : I ⊆ J) : sys I ⊆ sys J :=
  union_subset_union Subset.rfl (biUnion_subset_biUnion_of_subset_left tile s)

lemma fullGood (n : ℕ) : Good (full n) := packGood _ _

lemma inFull (g : Good I) (l : I.card ≤ n) : I ⊆ full n :=
  inPack g (fun _ _ => trivial) l

lemma sysTight (g : Good I) : Tight (sys I) := by
  obtain ⟨_,c,e⟩ := facts g
  refine ⟨card_pos.mp (by omega),?_⟩
  rw [c,e]
  rcases g.sizes with ⟨h,_⟩|rfl
  · omega
  simp [pts,base,babies]

/-- Every reserved pair in any stage has a witness of size one or two. -/
lemma takenSupported (g : Good I) : taken I ⊆ pairs (sys I) 2 := by
  induction g with
  | nil =>
    intro p u
    have b : base.card = 3 := by decide
    simp only [taken,biUnion_empty,union_empty,pp] at u
    obtain ⟨s,c⟩ := mem_powersetCard.mp u
    apply LinkCount.memPairs.mpr
    exact ⟨1,by decide,c,{base},subset_union_left,Block.singleT b,card_singleton _,
      by rwa [Block.singleV]⟩
  | @step I p g h ih =>
    rw [tkIns,sysIns]
    apply union_subset (ih.trans (Six.monoPairs subset_union_left le_rfl))
    intro q t
    obtain ⟨v,c⟩ := mem_powersetCard.mp t
    obtain ⟨_,u,w⟩ := tileFacts h
    obtain ⟨s,e,n⟩ := legalInfo h
    have ht : Tight (tile p) := by
      refine ⟨card_pos.mp (by omega),?_⟩
      rw [w,u,room,card_union_of_disjoint (Disjoint.mono_left s (kidsDis n).symm),e,bornTwo]
    exact LinkCount.memPairs.mpr ⟨2,le_rfl,c,tile p,subset_union_right,ht,u,by rwa [w]⟩

theorem exactPayment (l : 4 ≤ k) (h : k ≤ 4*n) :
    pairs (sys (full n)) (k/2) = taken (full n) :=
  Subset.antisymm (reserved h) ((takenSupported (fullGood n)).trans
    (Six.monoPairs Subset.rfl (by omega)))

/-- The paper's construction with all possible choices of the next request. -/
def requests (k : ℕ) (I : Shape) := pairs (sys I) (k/2) \ taken I

inductive Built (k : ℕ) : Shape → Prop where
  | first : Built k {seed}
  | step {I : Shape} {p : Node} : Built k I → p ∈ requests k I → Built k (insert p I)

lemma requestInfo (g : Good I) (z : I ≠ ∅) (r : p ∈ requests k I) :
    p ∈ legal I ∧ p ∈ full (depth k) := by
  obtain ⟨m,x⟩ := mem_sdiff.mp r
  obtain ⟨j,l,c,S,s,t,e,v⟩ := LinkCount.memPairs.mp m
  constructor
  · rw [legal,ite_eq_right z]
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨(facts g).2.2 ▸ v.trans (monoV s),c⟩,x⟩
  rcases (bound g s t.1).2 t.2 with ⟨_,_,b⟩|⟨J,u,a,o,y⟩
  · exact (x (b (mem_powersetCard.mpr ⟨v,c⟩))).elim
  rw [y] at v
  have b : J ≠ ∅ := by
    rintro rfl
    simp [pts,babies] at v
    exact x (mem_union_left _ (mem_powersetCard.mpr ⟨v,c⟩))
  have d : p ∈ legal J := by
    rw [legal,ite_eq_right b]
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨v,c⟩,fun w => x (tkMono u w)⟩
  apply inFull (a.step d) _ (mem_insert_self _ _)
  rw [card_insert_of_notMem (legalInfo d).2.2,depth]
  omega

lemma Built.info (w : Built k I) :
    Good I ∧ I ≠ ∅ ∧ I ⊆ full (depth k) := by
  induction w with
  | first =>
    exact ⟨Good.nil.step (show seed ∈ legal ∅ by simp [legal]),(singleton_nonempty _).ne_empty,
      singleton_subset_iff.mpr (rootFull (by unfold depth;omega))⟩
  | step _ h ih =>
    obtain ⟨x,y⟩ := requestInfo ih.1 ih.2.1 h
    exact ⟨ih.1.step x,(insert_nonempty _ _).ne_empty,insert_subset y ih.2.2⟩

lemma stoppedContains (a : Built k I) (t : requests k I = ∅)
    (g : Good J) (l : J.card ≤ depth k) : J ⊆ I := by
  induction g with
  | nil => exact empty_subset _
  | @step J p g h ih =>
    rw [card_insert_of_notMem (legalInfo h).2.2] at l
    have s := ih (by omega)
    apply insert_subset _ s
    by_contra n
    have r := up h s n a.info.1
    rw [legal,ite_eq_right a.info.2.1] at r
    obtain ⟨b,c,_⟩ := legalInfo h
    by_cases z : J = ∅
    · subst J
      simp [legal] at h
      exact n (h.symm ▸ a.info.1.root a.info.2.1)
    have e : (sys J).card ≤ k/2 := by
      have := (facts g).2.1
      have : 0 < J.card := card_pos.mpr (nonempty_iff_ne_empty.mpr z)
      unfold depth at l
      omega
    have w : p ∈ requests k I := mem_sdiff.mpr
      ⟨LinkCount.memPairs.mpr ⟨_,e,c,sys J,sys_mono s,sysTight g,rfl,by rw [(facts g).2.2];exact b⟩,
        (mem_sdiff.mp r).2⟩
    exact notMem_empty _ (t ▸ w)

theorem orderIndependent (a : Built k I) (t : requests k I = ∅) : I = full (depth k) := by
  refine Subset.antisymm a.info.2.2 ?_
  intro p v
  obtain ⟨J,⟨g,l⟩,_,rfl⟩ := packMem.mp v
  exact stoppedContains a t g.1 l g.mem

theorem completion {I : Shape} (a : Built k I) :
    ∃ J, I ⊆ J ∧ Built k J ∧ requests k J = ∅ := by
  by_cases z : requests k I = ∅
  · exact ⟨I,Subset.rfl,a,z⟩
  obtain ⟨p,w⟩ := nonempty_iff_ne_empty.mpr z
  obtain ⟨J,s,b,t⟩ := completion (a.step w)
  exact ⟨J,(subset_insert _ _).trans s,b,t⟩
termination_by (full (depth k)).card - I.card
decreasing_by
  have y := (a.step w).info.2.2
  have m := card_le_card y
  have n := (legalInfo (requestInfo a.info.1 a.info.2.1 w).1).2.2
  rw [card_insert_of_notMem n] at m ⊢
  omega

theorem greedyEnds (k : ℕ) : ∃! I, Built k I ∧ requests k I = ∅ := by
  obtain ⟨J,_,a,t⟩ := completion (Built.first (k:=k))
  exact ⟨J,⟨a,t⟩,fun I y => (orderIndependent y.1 y.2).trans (orderIndependent a t).symm⟩

theorem algorithm41 (l : 4 ≤ k) (e : Even k) :
    let r := depth k
    let I := full r
    Built k I ∧ requests k I = ∅ ∧ Adm k (sys I) ∧
    I.card = Rec.cumulative r ∧ I.card ≤ Rec.Nr r ∧ (sys I).card = 2*I.card+1 ∧
    (V (sys I)).card = 2*I.card+3 ∧ (taken I).card = 6*I.card+2 ∧
    pairs (sys I) (k/2) = taken I := by
  obtain ⟨J,⟨b,t⟩,_⟩ := greedyEnds k
  have h := orderIndependent b t
  subst J
  have g := fullGood (depth k)
  have w := g.sizes.resolve_right b.info.2.1
  refine ⟨b,t,admissible g l e,sizeFull _,(sizeFull _).le.trans (Rec.coarseCount _),
    (facts g).2.1,((facts g).2.2 ▸ ?_),w.2,exactPayment l ?_⟩
  · exact w.1
  unfold depth
  obtain ⟨i,x⟩ := e
  omega

#print axioms greedyEnds
#print axioms algorithm41

end
end BES.Construct
end
