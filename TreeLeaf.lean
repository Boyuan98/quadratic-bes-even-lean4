module
public import TreeBase
@[expose] public section
namespace BES.Tree
open Finset
open scoped Classical
noncomputable section
variable {I J K B S T H : Shape} {p q r : Node} {i j l n m : ℕ}

lemma down (h : p ∈ legal I) (s : J ⊆ I) (u : p ⊆ pts J) : p ∈ legal J := by
  by_cases z : I = ∅
  · have : J = ∅ := Subset.antisymm (s.trans z.subset) (empty_subset _)
    rwa [this,← z]
  have c := (legalInfo h).2.1
  rw [legal,ite_eq_right z] at h
  have o := fun m => (mem_sdiff.mp h).2 (tkMono s m)
  by_cases y : J = ∅
  · subst J
    simp [pts,babies] at u
    exact (o (mem_union_left _ (mem_powersetCard.mpr ⟨u,c⟩))).elim
  rw [legal,ite_eq_right y]
  exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨u,c⟩,o⟩

lemma freshLeaf (g : Good I) (h : p ∈ legal I) : p ∈ leaves (insert p I) := by
  obtain ⟨s,_,n⟩ := legalInfo h
  rw [leaves,vIns]
  exact mem_filter.mpr ⟨mem_insert_self _ _,Disjoint.mono_right (union_subset s g.v) (kidsDis n)⟩
lemma leafIns (g : Good I) (h : p ∈ legal I) :
    leaves (insert p I) = insert p ((leaves I).filter fun q => Disjoint (born q) p) := by
  ext q
  by_cases e : q = p
  · subst q
    exact iff_of_true (freshLeaf g h) (mem_insert_self _ _)
  simp only [leaves,vIns,mem_filter,mem_insert,e,false_or,disjoint_union_right]
  tauto
lemma leafSub (s : J ⊆ I) (h : p ∈ leaves I) (m : p ∈ J) : p ∈ leaves J :=
  mem_filter.mpr ⟨m,Disjoint.mono_right (monoV s) (mem_filter.mp h).2⟩
lemma cut (h : p ∈ leaves I) : V I ⊆ pts (I.erase p) → p ⊆ pts (I.erase p) :=
  fun v => (show p ⊆ V I from fun _ m => mem_biUnion.mpr ⟨p,(mem_filter.mp h).1,m⟩).trans v

lemma away (g : Good I) (s : T ⊆ leaves I) : V I ⊆ pts (I \ T) := by
  intro x h
  rcases mem_union.mp (g.v h) with z|z
  · exact mem_union_left _ z
  obtain ⟨q,y,v⟩ := mem_biUnion.mp z
  exact mem_union_right _ (mem_biUnion.mpr ⟨q,mem_sdiff.mpr ⟨y,
    fun k => disjoint_left.mp (mem_filter.mp (s k)).2 v h⟩,v⟩)

lemma eraseLeaf (g : Good I) (h : p ∈ leaves I) :
    Good (I.erase p) ∧ p ∈ legal (I.erase p) := by
  induction g with
  | nil => simp [leaves] at h
  | @step J q a y ih =>
    have n := (legalInfo y).2.2
    by_cases e : p = q
    · subst q
      rw [erase_insert n]
      exact ⟨a,y⟩
    rw [leafIns a y] at h
    obtain ⟨m,d⟩ := mem_filter.mp ((mem_insert.mp h).resolve_left e)
    obtain ⟨b,u⟩ := ih m
    have x : q ⊆ pts (J.erase p) := by
      intro i t
      have z := (legalInfo y).1 t
      rw [← insert_erase (mem_filter.mp m).1,ptIns] at z
      exact (mem_union.mp z).resolve_right (fun v => disjoint_left.mp d v t)
    rw [erase_insert_of_ne (Ne.symm e)]
    refine ⟨b.step (down y (erase_subset _ _) x),?_⟩
    have ne : J.erase p ≠ ∅ := by
      intro z
      have w := down y (erase_subset _ _) x
      simp [legal,z] at u w
      exact e (u.trans w.symm)
    rw [legal,ite_eq_right ne] at u
    rw [legal,ite_eq_right (insert_nonempty _ _).ne_empty,free,tkIns]
    obtain ⟨r,o⟩ := mem_sdiff.mp u
    refine mem_sdiff.mpr ⟨ppMono (ptMono (subset_insert _ _)) r,fun z => ?_⟩
    have v := (mem_powersetCard.mp ((mem_union.mp z).resolve_left o)).1
    have sub : p ⊆ q := by
      intro i t
      exact (mem_union.mp (v t)).resolve_right (fun k =>
        disjoint_left.mp (kidsDis n) k ((a.info (mem_filter.mp m).1).1 t))
    exact e (eq_of_subset_of_card_le sub (by rw [(legalInfo y).2.1,(mem_powersetCard.mp r).2]))

lemma trim (g : Good I) (s : T ⊆ leaves I) : Good (I \ T) := by
  induction T using Finset.induction_on generalizing I with
  | empty => simpa
  | @insert p T n ih =>
    have h := s (mem_insert_self _ _)
    have e : I \ insert p T = (I.erase p) \ T := by ext; simp;tauto
    rw [e]
    apply ih (eraseLeaf g h).1
    intro q y
    have m := s (mem_insert_of_mem y)
    exact leafSub (erase_subset _ _) m (mem_erase.mpr ⟨by rintro rfl;contradiction,(mem_filter.mp m).1⟩)

lemma extraLeaf (g : Good I) (t : Good J) (s : J ⊂ I) : ∃ p ∈ leaves I, p ∉ J := by
  induction g generalizing J with
  | nil => exact (s.2 (empty_subset _)).elim
  | @step K p a h ih =>
    by_cases n : p ∈ J
    · have l := leafSub s.1 (freshLeaf a h) n
      have k : J.erase p ⊂ K := by
        refine ⟨fun _ m => (mem_insert.mp (s.1 (mem_erase.mp m).2)).resolve_left (mem_erase.mp m).1,?_⟩
        exact fun y => s.2 (insert_subset n (y.trans (erase_subset _ _)))
      obtain ⟨q,w,z⟩ := ih (eraseLeaf t l).1 k
      have neq : q ≠ p := by rintro rfl;exact (legalInfo h).2.2 (mem_filter.mp w).1
      have nj : q ∉ J := fun m => z (mem_erase.mpr ⟨neq,m⟩)
      rw [leafIns a h]
      exact ⟨q,mem_insert_of_mem (mem_filter.mpr ⟨w,Disjoint.mono_right (t.info n).1 (kidsDis nj)⟩),nj⟩
    exact ⟨p,freshLeaf a h,n⟩

end
end BES.Tree
end
