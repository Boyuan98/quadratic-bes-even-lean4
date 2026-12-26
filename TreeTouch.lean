module
public import TreeLeaf
@[expose] public section
namespace BES.Tree
open Finset
open scoped Classical
noncomputable section
variable {I J K B S T H : Shape} {p q r : Node} {i j l n m : ℕ}

lemma Good.num (g : Good I) : (legal I).card = M I.card := by
  by_cases n : I = ∅
  · subst I;simp [legal,M]
  obtain ⟨x,y⟩ := g.sizes.resolve_right n
  have k := card_sdiff_add_card_eq_card g.res
  rw [y,show (pp (pts I)).card = (2*I.card+3)*(2*I.card+2)/2 by
    rw [pp,card_powersetCard,x,Nat.choose_two_right];rfl] at k
  rw [legal,ite_eq_right n,free,M]
  have e : (2*I.card+3)*(2*I.card+2) = 4*I.card*I.card+10*I.card+6 := by ring
  rw [e] at k
  simp only [Nat.mul_assoc] at *
  omega

lemma avoidLast (g : Good I) (h : p ∈ legal I) :
    q ∈ legal (insert p I) ∧ Disjoint (born p) q ↔ q ∈ legal I ∧ q ≠ p := by
  have n := (legalInfo h).2.2
  have x := kidsDis n
  rw [legal,ite_eq_right (insert_nonempty _ _).ne_empty,free,tkIns,ptIns]
  constructor
  · rintro ⟨w,d⟩
    obtain ⟨k,b⟩ := mem_sdiff.mp w
    obtain ⟨u,c⟩ := mem_powersetCard.mp k
    have s : q ⊆ pts I := fun _ m =>
      (mem_union.mp (u m)).resolve_right (fun r => disjoint_left.mp d r m)
    have o : q ∉ taken I := fun m => b (mem_union_left _ m)
    by_cases z : I = ∅
    · subst I
      simp [pts,babies] at s
      exact (o (mem_union_left _ (mem_powersetCard.mpr ⟨s,c⟩))).elim
    rw [legal,ite_eq_right z]
    exact ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨s,c⟩,o⟩,by
      rintro rfl;exact b (mem_union_right _ (mem_powersetCard.mpr ⟨subset_union_left,c⟩))⟩
  rintro ⟨v,e⟩
  obtain ⟨s,c,_⟩ := legalInfo v
  have d := Disjoint.mono_right s x
  by_cases z : I = ∅
  · simp [legal,z] at h v
    exact (e (v.trans h.symm)).elim
  rw [legal,ite_eq_right z] at v
  refine ⟨mem_sdiff.mpr ⟨ppMono subset_union_left (mem_sdiff.mp v).1,?_⟩,d⟩
  intro m
  have b := (mem_powersetCard.mp ((mem_union.mp m).resolve_left (mem_sdiff.mp v).2)).1
  have sub : q ⊆ p := fun _ y => (mem_union.mp (b y)).resolve_right
    (fun r => disjoint_left.mp d r y)
  exact e (eq_of_subset_of_card_le sub (by rw [c,(legalInfo h).2.1]))

def hits (T : Shape) (q : Node) := T.filter (fun p => ¬ Disjoint (born p) q)
def bucket (I T : Shape) (i : ℕ) := (legal I).filter (fun p => (hits T p).card = i)
lemma hitLe (q : Node) (T : Shape) : (hits T q).card ≤ q.card := by
  have z : ∀ p ∈ hits T q, ∃ x ∈ q, x ∈ born p := by
    intro p m
    obtain ⟨x,a,b⟩ := not_disjoint_iff.mp (mem_filter.mp m).2
    exact ⟨x,b,a⟩
  choose! f h g using z
  exact card_le_card_of_injOn f (fun p m => h p m)
    (fun p u r v e => by
      by_contra n
      exact disjoint_left.mp (bornDis n) (g p u) (e.symm ▸ g r v))

lemma zeroCount (g : Good I) (s : T ⊆ leaves I) :
    (bucket I T 0).card + T.card = M (I.card - T.card) := by
  induction T using Finset.induction_on generalizing I with
  | empty => simpa [bucket,hits] using g.num
  | @insert p T n ih =>
    have h := s (mem_insert_self _ _)
    obtain ⟨a,u⟩ := eraseLeaf g h
    have m := (mem_filter.mp h).1
    have st : T ⊆ leaves (I.erase p) := by
      intro q y
      have w := s (mem_insert_of_mem y)
      exact leafSub (erase_subset _ _) w (mem_erase.mpr ⟨by rintro rfl;contradiction,(mem_filter.mp w).1⟩)
    have e : ∀ q, q ∈ legal I ∧ Disjoint (born p) q ↔ q ∈ legal (I.erase p) ∧ q ≠ p := by
      intro q
      simpa only [insert_erase m] using (avoidLast (q:=q) a u)
    have eq : bucket I (insert p T) 0 = (bucket (I.erase p) T 0).erase p := by
      ext q
      have l := e q
      by_cases b : Disjoint (born p) q
      · simp [bucket,hits,b,filter_insert] at l ⊢
        tauto
      have k : p ∈ hits (insert p T) q := mem_filter.mpr ⟨mem_insert_self _ _,b⟩
      have ne := card_pos.mpr (show (hits (insert p T) q).Nonempty from ⟨p,k⟩)
      simp only [bucket,mem_filter,mem_erase]
      have z := ne.ne'
      tauto
    have ok : p ∈ bucket (I.erase p) T 0 := by
      refine mem_filter.mpr ⟨u,card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)⟩
      intro q y
      have w := s (mem_insert_of_mem (mem_filter.mp y).1)
      exact (mem_filter.mp y).2 (Disjoint.mono_right (show p ⊆ V I from
        fun _ r => mem_biUnion.mpr ⟨p,m,r⟩) (mem_filter.mp w).2)
    rw [eq,card_insert_of_notMem n]
    have b := ih a st
    rw [card_erase_of_mem m, Nat.sub_sub,add_comm 1] at b
    have := card_pos.mpr (show (bucket (I.erase p) T 0).Nonempty from ⟨p,ok⟩)
    rw [card_erase_of_mem ok]
    omega

end
end BES.Tree
end
