module
public import SixReward
@[expose] public section
namespace BES.Six
open Finset Block Chains Reserve TypeA TypeB Incidence Growth GlobalCount Charge LinkCount
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}
variable {C I L : Finset (Fam α)} {M P U Z H E : Fam α}
def Ticket (G : Fam α) (I : Finset (Fam α)) (p : Finset α) :=
  p ∉ shadow G ∧ ((∃ K ⊆ I.biUnion id, Record3 G K p) ∨ (p ∈ I.biUnion near ∧ Spare G p))

def Bill (G : Fam α) (I : Finset (Fam α)) (Z : Fam α) (C : Finset (Fam α)) :=
  (∀ p ∈ Z, Ticket G I p) ∧ ∀ K ∈ C, K ⊆ I.biUnion id ∧ Rich G K

lemma Bill.mono (h : Bill G L Z C) (s : L ⊆ I) : Bill G I Z C := by
  have u := biUnion_subset_biUnion_of_subset_left id s
  constructor
  · intro p m
    obtain ⟨o,v⟩ := h.1 _ m
    refine ⟨o,?_⟩
    rcases v with ⟨K,k,y⟩|⟨k,y⟩
    · exact .inl ⟨K,k.trans u,y⟩
    exact .inr ⟨biUnion_subset_biUnion_of_subset_left near s k,y⟩
  exact fun K m => ⟨(h.2 K m).1.trans u,(h.2 K m).2⟩

lemma billBig (a : Adm k G) (hk : 12 ≤ k) (no : NoSix G) (y : Pays G I C) :
    ∃ Z D, Bill G I Z D ∧ 2*C.card ≤ Z.card + 2*D.card := by
  have get : ∀ K ∈ C, Reward G K 2 := by
    intro K m
    have act := (y K m).1
    have copy := act
    obtain ⟨B,D,X,Y,p,E,l,rfl,_⟩ := copy
    rcases l.kind with c|⟨c,_⟩
    · exact singleReward a hk no l c le_rfl (fun _ => act)
    exact .inl ((doubleReward a hk no l c).resolve_right (fun h => h.1 act))
  let D := C.filter (Rich G)
  have sub : D ⊆ C := filter_subset _ _
  have ex : ∀ K ∈ C \ D, ∃ Z : Fam α, 2 ≤ Z.card ∧ ∀ p ∈ Z, Record3 G K p ∧ p ∉ shadow G := by
    intro K m
    obtain ⟨u,v⟩ := mem_sdiff.mp m
    exact (get K u).resolve_left (fun z => v (mem_filter.mpr ⟨u,z⟩))
  choose! f sz w using ex
  have d : (↑(C \ D) : Set (Fam α)).PairwiseDisjoint f := by
    intro K m J n diff
    exact disjoint_left.mpr fun p u v => diff (unique3 a hk no (w K m p u).1 (w J n p v).1)
  refine ⟨(C \ D).biUnion f,D,⟨?_,fun K m => ⟨(y K (sub m)).2,(mem_filter.mp m).2⟩⟩,?_⟩
  · intro p m
    obtain ⟨K,h,i⟩ := mem_biUnion.mp m
    exact ⟨(w K h p i).2,.inl ⟨K,(y K (mem_sdiff.mp h).1).2,(w K h p i).1⟩⟩
  rw [card_biUnion d]
  have t : ∑ _K ∈ C \ D, 2 ≤ ∑ K ∈ C \ D, (f K).card := sum_le_sum sz
  rw [sum_const,smul_eq_mul] at t
  have := card_sdiff_add_card_eq_card sub
  omega

lemma billSmall (a : Adm k G) (hk : 12 ≤ k) (no : NoSix G)
    (sub : I ⊆ branches G) (closed : Shut G I) (con : Linked I) (b : 2 ≤ I.card) :
    ∃ Z C, Bill G I Z C ∧ 1 ≤ Z.card + 2*C.card := by
  obtain ⟨B,i⟩ := card_pos.mp (show 0 < I.card by omega)
  have s := singleton_subset_iff.mpr i
  have ne : ({B} : Finset (Fam α)) ≠ I := fun e => by rw [← e,card_singleton] at b;omega
  obtain ⟨U,h,D,d,out,p,cb,cd,x,y⟩ := cut sub con s (by simp) ne
  have choice : ∃ H ∈ I, ∃ J ∈ I, H ≠ J ∧ p ∈ near H ∧ p ∈ near J ∧
      (p ∈ shadow G → p ∈ shadow H) := by
    by_cases t : p ∈ shadow G
    · obtain ⟨H,r,v⟩ := closed p (mem_biUnion.mpr ⟨U,s h,x⟩) t
      have z := shNear (tripleSub a (branchMem.mp (sub r)).sub) v
      by_cases u : H = U
      · subst H; exact ⟨U,s h,D,d,fun eq => out (eq ▸ h),z,y,fun _ => v⟩
      exact ⟨H,r,U,s h,u,z,x,fun _ => v⟩
    exact ⟨U,s h,D,d,fun eq => out (eq ▸ h),x,y,fun m => (t m).elim⟩
  obtain ⟨H,m,J,j,diff,u,v,o⟩ := choice
  obtain ⟨X,Y,l⟩ := Charge.link a (branchMem.mp (sub m)) (branchMem.mp (sub j)) diff u v o
  have inc : X ∪ Y ⊆ I.biUnion id := union_subset (l.x.trans (subset_biUnion_of_mem id m))
    (l.y.trans (subset_biUnion_of_mem id j))
  have yes : Rich G (X ∪ Y) → ∃ Z C, Bill G I Z C ∧ 1 ≤ Z.card + 2*C.card := by
    intro w
    exact ⟨∅,{X ∪ Y},⟨by simp,by simpa using And.intro inc w⟩,by simp⟩
  rcases l.kind with c|⟨c,_⟩
  · rcases singleReward a hk no l c (by decide : 1 ≤ 2) (by omega) with w|⟨Z,r,z⟩
    · exact yes w
    exact ⟨Z,∅,⟨fun q k => ⟨(z q k).2,.inl ⟨_,inc,(z q k).1⟩⟩,by simp⟩,by omega⟩
  rcases doubleReward a hk no l c with w|⟨_,sp⟩
  · exact yes w
  have t : Ticket G I p := ⟨sp.1,.inr ⟨mem_biUnion.mpr ⟨H,m,u⟩,sp⟩⟩
  exact ⟨{p},∅,⟨by simpa using t,by simp⟩,by simp⟩

end BES.Six
end
