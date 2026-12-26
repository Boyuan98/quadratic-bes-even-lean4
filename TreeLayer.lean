module
public import TreeDegree
@[expose] public section
namespace BES.Tree
open Finset
open scoped Classical
noncomputable section
variable {I J K B S T H : Shape} {p q r : Node} {i j l n m : ℕ}

def level : ℕ → Finset Shape
 | 0 => {∅}
 | j+1 => (level j).biUnion fun I => (legal I).image (fun p => insert p I)
lemma Good.mem (g : Good I) : I ∈ level I.card := by
  induction g with
  | nil => simp [level]
  | @step J p _ h ih =>
    rw [card_insert_of_notMem (legalInfo h).2.2,level]
    exact mem_biUnion.mpr ⟨J,ih,mem_image.mpr ⟨p,h,rfl⟩⟩
lemma lev : I ∈ level j ↔ Good I ∧ I.card = j := by
  refine ⟨?_,by rintro ⟨g,rfl⟩;exact g.mem⟩
  induction j generalizing I with
  | zero => simp [level];rintro rfl;exact ⟨.nil,rfl⟩
  | succ j ih =>
    rw [level]
    intro u
    obtain ⟨J,h,v⟩ := mem_biUnion.mp u
    obtain ⟨p,k,rfl⟩ := mem_image.mp v
    exact ⟨(ih h).1.step k,by rw [card_insert_of_notMem (legalInfo k).2.2,(ih h).2]⟩

def above (B : Shape) (j : ℕ) := (level j).filter fun I => B ⊆ I
def live (B I : Shape) := leaves I \ B
def state (B : Shape) (j l : ℕ) := (above B j).filter fun I => (live B I).card = l
def N (B : Shape) (j l : ℕ) := (state B j l).card
def edge (I J : Shape) := ∃ p ∈ legal I, J = insert p I
lemma abv : I ∈ above B j ↔ (Good I ∧ I.card = j) ∧ B ⊆ I := by simp [above,lev]
lemma liveSub : live B I ⊆ I := sdiff_subset.trans (filter_subset _ _)
lemma liveStep (g : Good I) (h : p ∈ legal I) (s : B ⊆ I) :
    (live B (insert p I)).card + (hits (live B I) p).card = (live B I).card + 1 := by
  have n : p ∉ B := fun m => (legalInfo h).2.2 (s m)
  have e : live B (insert p I) = insert p ((live B I).filter (fun q => Disjoint (born q) p)) := by
    ext q
    by_cases v : q = p
    · subst q;simp [live,freshLeaf g h,n]
    simp only [live,leafIns g h,mem_sdiff,mem_insert,mem_filter,v,false_or];tauto
  have o : p ∉ ((live B I).filter (fun q => Disjoint (born q) p)) :=
    fun m => (legalInfo h).2.2 (liveSub (mem_filter.mp m).1)
  rw [e,card_insert_of_notMem o,add_right_comm]
  exact congrArg (· + 1) (card_filter_add_card_filter_not (s:=live B I) (fun q => Disjoint (born q) p))

lemma parents (u : J ∈ above B (j+1)) :
    ((above B j).filter (fun I => edge I J)).card = (live B J).card := by
  obtain ⟨⟨g,c⟩,s⟩ := abv.mp u
  have eq : (above B j).filter (fun I => edge I J) = (live B J).image (fun p => J.erase p) := by
    ext I
    constructor
    · intro w
      obtain ⟨x,p,h,rfl⟩ := mem_filter.mp w
      have n := (legalInfo h).2.2
      exact mem_image.mpr ⟨p,mem_sdiff.mpr ⟨freshLeaf (abv.mp x).1.1 h,fun z => n ((abv.mp x).2 z)⟩,
        erase_insert n⟩
    intro v
    obtain ⟨p,w,rfl⟩ := mem_image.mp v
    obtain ⟨k,n⟩ := mem_sdiff.mp w
    obtain ⟨a,y⟩ := eraseLeaf g k
    have m := liveSub w
    exact mem_filter.mpr ⟨abv.mpr ⟨⟨a,by rw [card_erase_of_mem m,c];omega⟩,
      fun _ h => mem_erase.mpr ⟨by rintro rfl;contradiction,s h⟩⟩,p,y,(insert_erase m).symm⟩
  rw [eq]
  apply card_image_of_injOn
  intro p h q _ e
  by_contra n
  have y : p ∈ J.erase q := mem_erase.mpr ⟨n,liveSub h⟩
  dsimp only at e
  rw [← e] at y
  exact notMem_erase _ _ y

def outs (B I : Shape) (l : ℕ) :=
  (legal I).filter (fun p => (live B (insert p I)).card = l)
lemma children (u : I ∈ above B j) :
    ((state B (j+1) l).filter (edge I)).card = (outs B I l).card := by
  obtain ⟨⟨g,c⟩,s⟩ := abv.mp u
  have eq : (state B (j+1) l).filter (edge I) = (outs B I l).image (fun p => insert p I) := by
    ext J
    constructor
    · intro h
      obtain ⟨x,p,y,rfl⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨y,(mem_filter.mp x).2⟩,rfl⟩
    intro h
    obtain ⟨p,v,rfl⟩ := mem_image.mp h
    obtain ⟨y,z⟩ := mem_filter.mp v
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨abv.mpr ⟨⟨g.step y,by
      rw [card_insert_of_notMem (legalInfo y).2.2,c]⟩,s.trans (subset_insert _ _)⟩,z⟩,p,y,rfl⟩
  rw [eq]
  apply card_image_of_injOn
  intro p h q _ e
  dsimp only at e
  exact (mem_insert.mp (show p ∈ insert q I from e ▸ mem_insert_self _ _)).resolve_right
    (legalInfo (mem_filter.mp h).1).2.2

lemma transpose (B : Shape) (j l : ℕ) :
    l*N B (j+1) l = ∑ I ∈ above B j, (outs B I l).card := by
  have a : ∀ J ∈ state B (j+1) l, (∑ I ∈ above B j, if edge I J then 1 else 0 : ℕ) = l := by
    intro J u
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,parents (mem_filter.mp u).1,(mem_filter.mp u).2]
  have b : ∀ I ∈ above B j, (∑ J ∈ state B (j+1) l, if edge I J then 1 else 0 : ℕ) = (outs B I l).card := by
    intro I u
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,children u]
  rw [← sum_congr rfl b,sum_comm,sum_congr rfl a,sum_const,smul_eq_mul,mul_comm];rfl

end
end BES.Tree
end
