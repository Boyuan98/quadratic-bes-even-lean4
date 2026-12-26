module
public import Recurrence
public import Mathlib.Logic.Equiv.Finset
@[expose] public section
namespace BES.Tree
open Finset
open scoped Classical
noncomputable section
abbrev Node := Finset ℕ
abbrev Shape := Fam ℕ
variable {I J K B S T H : Shape} {p q r : Node} {i j l n m : ℕ}

def seed : Node := {0,1}
def base : Node := {0,1,2}
def born (p : Node) : Node := {2*Encodable.encode p+3,2*Encodable.encode p+4}
def babies (I : Shape) := I.biUnion born
def pts (I : Shape) := base ∪ babies I
def pp (p : Node) := p.powersetCard 2
def room (p : Node) := p ∪ born p
def taken (I : Shape) := pp base ∪ I.biUnion (fun p => pp (room p))
def free (I : Shape) := pp (pts I) \ taken I
def legal (I : Shape) := if I = ∅ then {seed} else free I
def leaves (I : Shape) := I.filter fun p => Disjoint (born p) (V I)
inductive Good : Shape → Prop where
 | nil : Good ∅
 | step {I : Shape} {p : Node} : Good I → p ∈ legal I → Good (insert p I)

lemma bornTwo (p : Node) : (born p).card = 2 := card_pair (by omega)
lemma bornBase (p : Node) : Disjoint (born p) base := by
  simp [born,base,disjoint_left]
lemma bornDis (e : p ≠ q) : Disjoint (born p) (born q) := by
  have h : Encodable.encode p ≠ Encodable.encode q := fun h => e (Encodable.encode_injective h)
  simp only [disjoint_left,born,mem_insert,mem_singleton];intro x;omega
lemma kidsDis (h : p ∉ I) : Disjoint (born p) (pts I) := by
  refine disjoint_union_right.mpr ⟨bornBase _,disjoint_left.mpr ?_⟩
  intro x m y
  obtain ⟨q,w,z⟩ := mem_biUnion.mp y
  exact disjoint_left.mp (bornDis (show p ≠ q by rintro rfl;contradiction)) m z
lemma ptIns : pts (insert p I) = pts I ∪ born p := by
  simp [pts,babies,union_assoc,union_comm]
lemma tkIns : taken (insert p I) = taken I ∪ pp (room p) := by
  simp [taken,union_left_comm,union_comm]
lemma vIns : V (insert p I) = p ∪ V I := by simp [V]
lemma ptMono (s : I ⊆ J) : pts I ⊆ pts J :=
  union_subset_union Subset.rfl (biUnion_subset_biUnion_of_subset_left born s)
lemma tkMono (s : I ⊆ J) : taken I ⊆ taken J :=
  union_subset_union Subset.rfl (biUnion_subset_biUnion_of_subset_left _ s)
lemma ppMono (s : p ⊆ q) : pp p ⊆ pp q := fun _ h =>
  mem_powersetCard.mpr ⟨(mem_powersetCard.mp h).1.trans s,(mem_powersetCard.mp h).2⟩
lemma bornSub (h : p ∈ I) : born p ⊆ pts I :=
  fun _ m => mem_union_right _ (mem_biUnion.mpr ⟨p,h,m⟩)
lemma legalInfo (h : p ∈ legal I) : p ⊆ pts I ∧ p.card = 2 ∧ p ∉ I := by
  by_cases z : I = ∅
  · subst I
    simp [legal] at h
    subst p
    exact ⟨by decide,rfl,by simp⟩
  rw [legal,ite_eq_right z] at h
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  obtain ⟨s,c⟩ := mem_powersetCard.mp u
  exact ⟨s,c,fun m => v (mem_union_right _ (mem_biUnion.mpr
    ⟨p,m,mem_powersetCard.mpr ⟨subset_union_left,c⟩⟩))⟩
lemma Good.info (g : Good I) (m : p ∈ I) : p ⊆ pts I ∧ p.card = 2 ∧ Disjoint (born p) p := by
  induction g with
  | nil => simp at m
  | @step J q _ h ih =>
    rcases mem_insert.mp m with rfl|w
    · obtain ⟨s,c,n⟩ := legalInfo h
      exact ⟨s.trans (ptMono (subset_insert _ _)),c,Disjoint.mono_right s (kidsDis n)⟩
    exact ⟨(ih w).1.trans (ptMono (subset_insert _ _)),(ih w).2⟩
lemma Good.v (g : Good I) : V I ⊆ pts I := by
  exact biUnion_subset.mpr fun _ m => (g.info m).1
lemma Good.res (g : Good I) : taken I ⊆ pp (pts I) := by
  exact union_subset (ppMono subset_union_left) (biUnion_subset.mpr fun _ m =>
    ppMono (union_subset (g.info m).1 (bornSub m)))
lemma Good.root (g : Good I) (h : I ≠ ∅) : seed ∈ I := by
  induction g with
  | nil => contradiction
  | @step J p _ m ih =>
    by_cases z : J = ∅
    · simp [legal,z] at m
      simp [m]
    exact mem_insert_of_mem (ih z)
lemma Good.sizes (g : Good I) : (pts I).card = 2*I.card+3 ∧ (taken I).card = 6*I.card+2 ∨ I = ∅ := by
  induction g with
  | nil => exact .inr rfl
  | @step J p t h ih =>
    by_cases z : J = ∅
    · subst J
      simp [legal] at h
      subst p
      left
      rw [ptIns,tkIns,card_union_of_disjoint (kidsDis (notMem_empty _)).symm,bornTwo]
      have e : taken ∅ = pp base := by simp [taken]
      have a : pp base ∩ pp (room seed) = {seed} := by
        have k : base ∩ room seed = seed := by
          unfold room
          rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp (bornBase seed).symm,union_empty]
          decide
        ext q
        simp only [pp,mem_inter,mem_powersetCard,mem_singleton]
        exact ⟨fun w => eq_of_subset_of_card_le (k ▸ subset_inter w.1.1 w.2.1 : q ⊆ seed)
          (by rw [w.1.2];decide),by rintro rfl;exact ⟨⟨by decide,rfl⟩,subset_union_left,rfl⟩⟩
      have c : (room seed).card = 4 := by
        rw [room,card_union_of_disjoint (Disjoint.mono_left (by decide : seed ⊆ base) (bornBase _).symm),bornTwo];rfl
      rw [e,card_union,a,card_singleton,pp,pp,card_powersetCard,card_powersetCard,c]
      decide
    obtain ⟨x,y⟩ := ih.resolve_right z
    obtain ⟨s,c,n⟩ := legalInfo h
    have d : Disjoint (taken J) (pp (room p)) := by
      apply disjoint_left.mpr
      intro q u v
      have w := (mem_powersetCard.mp (t.res u)).1
      have e : q ⊆ p := by
        intro i m
        exact (mem_union.mp ((mem_powersetCard.mp v).1 m)).resolve_right
          (fun r => disjoint_left.mp (kidsDis n) r (w m))
      have eq := eq_of_subset_of_card_le e (by rw [c,(mem_powersetCard.mp v).2])
      subst q
      rw [legal,ite_eq_right z] at h
      exact (mem_sdiff.mp h).2 u
    have r : (room p).card = 4 := by
      rw [room,card_union_of_disjoint (Disjoint.mono_left s (kidsDis n).symm),c,bornTwo]
    left
    rw [ptIns,tkIns,card_union_of_disjoint (kidsDis n).symm,card_union_of_disjoint d,
      bornTwo,x,y,card_insert_of_notMem n,pp,card_powersetCard,r]
    norm_num [Nat.choose]
    omega

end
end BES.Tree
end
