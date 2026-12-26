module
public import BuildTight
public import Statement
@[expose] public section
namespace BES.Construct
open Finset BES.Tree
open scoped Classical
noncomputable section
variable {I J S T U : Shape} {p q : Node} {i j k n m : ℕ}

def full (n : ℕ) := Tree.pack (fun _ => True) n

lemma sizeFull (n : ℕ) : (full n).card = Rec.cumulative n := by
  have e : full n = (forest n).image key := by
    ext x
    simp [full,packMem,mem_image,fstMem,OK]
  rw [e,keyCount _ (fun _ h => (fstMem.mp h).1),forestSize]

lemma rootFull (l : 1 ≤ n) : seed ∈ full n := by
  have g := Good.step Good.nil (show seed ∈ legal ∅ by simp [legal])
  exact inPack g (d:=fun _ => True) (fun _ _ => trivial) (by simpa using l) (mem_insert_self _ _)

lemma admissible (g : Good I) (l : 4 ≤ k) (ev : Even k) : Adm k (sys I) := by
  refine ⟨(facts g).1,fun S s ne _ => ?_⟩
  obtain ⟨u,h⟩ := bound g s ne
  refine ⟨u,fun eq => ?_⟩
  by_contra bad
  obtain ⟨j,e⟩ := ev
  rcases h (by omega) with ⟨_,c,_⟩|⟨J,_,_,c,_⟩ <;> omega

lemma reserved (h : k ≤ 4*n) :
    pairs (sys (full n)) (k/2) ⊆ taken (full n) := by
  intro p m
  obtain ⟨j,r,c,S,s,t,e,v⟩ := (mem_filter.mp m).2
  rcases (bound (packGood _ _) s t.1).2 t.2 with ⟨_,_,b⟩|⟨J,u,g,a,b⟩
  · exact b (mem_powersetCard.mpr ⟨v,c⟩)
  rw [b] at v
  by_contra bad
  have z : J ≠ ∅ := by
    rintro rfl
    simp [pts,babies] at v
    exact bad (mem_union_left _ (mem_powersetCard.mpr ⟨v,c⟩))
  have y : p ∈ legal J := by
    rw [legal,ite_eq_right z]
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨v,c⟩,fun x => bad (tkMono u x)⟩
  have w : (insert p J).card ≤ n := by
    rw [card_insert_of_notMem (legalInfo y).2.2]
    omega
  have i : p ∈ full n := inPack (g.step y) (d:=fun _ => True) (fun _ _ => trivial) w (mem_insert_self _ _)
  exact bad (mem_union_right _ (mem_biUnion.mpr ⟨p,i,mem_powersetCard.mpr ⟨subset_union_left,c⟩⟩))

theorem construct (l : 4 ≤ k) (ev : Even k) (h : k ≤ 4*n) :
    Adm k (sys (full n)) ∧ (sys (full n)).card = 2*Rec.cumulative n+1 ∧
    (taken (full n)).card = 6*Rec.cumulative n+2 ∧
    pairs (sys (full n)) (k/2) ⊆ taken (full n) := by
  have g : Good (full n) := packGood _ _
  have y := (g.sizes.resolve_right (nonempty_iff_ne_empty.mp ⟨seed,rootFull (n:=n) (by omega)⟩)).2
  rw [← sizeFull]
  exact ⟨admissible g l ev,(facts g).2.1,y,reserved h⟩

end
end BES.Construct
end
