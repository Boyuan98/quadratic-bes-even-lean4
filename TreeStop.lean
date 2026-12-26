module
public import TreeStage
@[expose] public section
namespace BES.Tree
open Finset
open scoped Classical
noncomputable section
variable {I J K B S T H : Shape} {p q r : Node} {i j l n m : ℕ}

variable {d : Node → Prop}

lemma badAncestor (g : Good I) (w : ¬ OK d I) :
    ∃ J ⊆ I, main J ∧ OK d (prev J) ∧ ¬ d (key J) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    unfold OK at w
    push Not at w
    obtain ⟨p,h,y⟩ := w
    obtain ⟨J,s,t,e⟩ := principal g h
    by_cases v : OK d (prev J)
    · exact ⟨J,s,t,v,by rwa [e]⟩
    have b : prev J ⊆ I := (erase_subset _ _).trans s
    obtain ⟨K,z,u⟩ := ih _ ⟨b,fun a => notMem_erase _ _ (a (s t.mem))⟩ t.before.1 v
    exact ⟨_,z.trans b,u⟩

theorem deficit (d : Node → Prop) (n : ℕ) (h : ∀ I ∈ fail d n, 3 ≤ I.card) :
    150*Rec.cumulative n ≤ 150*(pack d n).card +
      (∑ I ∈ fail d n, charge I.card) * Rec.cumulative n := by
  let S := (forest n).filter (OK d)
  have eq : S.image key = pack d n := by
    ext p
    simp only [S,mem_image,mem_filter,fstMem,packMem]
    tauto
  have y := keyCount S (fun _ m => (fstMem.mp (mem_filter.mp m).1).1)
  rw [eq] at y
  have sub : forest n ⊆ S ∪ (fail d n).biUnion (fun B => descendants B n) := by
    intro I m
    by_cases v : OK d I
    · exact mem_union_left _ (mem_filter.mpr ⟨m,v⟩)
    obtain ⟨t,l⟩ := fstMem.mp m
    obtain ⟨B,b,g,o⟩ := badAncestor t.1 v
    exact mem_union_right _ (mem_biUnion.mpr ⟨B,failMem.mpr ⟨⟨g,(card_le_card b).trans l⟩,o⟩,
      mem_filter.mpr ⟨m,b⟩⟩)
  have z := (card_le_card sub).trans (card_union_le _ _)
  rw [forestSize,← y] at z
  apply (Nat.mul_le_mul_left 150 z).trans
  rw [mul_add,sum_mul]
  apply Nat.add_le_add_left
  apply (Nat.mul_le_mul_left 150 card_biUnion_le).trans
  rw [mul_sum]
  exact sum_le_sum fun _ m => loss (failMem.mp m).1.1.1 (h _ m) n

lemma stepPack (d : Node → Prop) (n : ℕ) :
    (pack d (n+1)).card = (pack d n).card + (success d (n+1)).card := by
  have e : pack d (n+1) = pack d n ∪ (success d (n+1)).image key := by
    ext p
    rw [packMem,mem_union,packMem,mem_image]
    constructor
    · rintro ⟨I,⟨g,l⟩,o,rfl⟩
      rcases Nat.lt_or_eq_of_le l with y|y
      · exact .inl ⟨_,⟨g,by omega⟩,o,rfl⟩
      exact .inr ⟨I,succMem.mpr ⟨⟨g,y⟩,o⟩,rfl⟩
    rintro (⟨I,⟨g,l⟩,o,rfl⟩|⟨I,y,rfl⟩)
    · exact ⟨I,⟨g,by omega⟩,o,rfl⟩
    obtain ⟨⟨g,l⟩,o⟩ := succMem.mp y
    exact ⟨I,⟨g,l.le⟩,o,rfl⟩
  have b : Disjoint (pack d n) ((success d (n+1)).image key) := by
    apply disjoint_left.mpr
    intro p h m
    obtain ⟨I,y,rfl⟩ := mem_image.mp m
    obtain ⟨J,⟨g,l⟩,_,z⟩ := packMem.mp h
    obtain ⟨⟨t,c⟩,_⟩ := succMem.mp y
    rw [g.uniq t z,c] at l
    omega
  rw [e,card_union_of_disjoint b,keyCount _ fun _ m => (succMem.mp m).1.1]

lemma rootMain : main {seed} := by
  have h : seed ∈ legal ∅ := by simp [legal]
  refine ⟨Good.nil.step h,?_⟩
  rw [show ({seed} : Shape) = insert seed ∅ from rfl,
    leafIns Good.nil h]
  simp [leaves]
lemma seedSub (h : Good I) (l : I ≠ ∅) : seed ∈ I := h.root l
lemma oneKey (g : main I) (l : I.card = 1) : key I = seed := by
  exact card_le_one.mp l.le _ g.mem _ (g.1.root (by intro e;rw [e,card_empty] at l;omega))
lemma start (h : d seed) : (success d 1).card = 1 ∧ (pack d 1).card = 1 := by
  have o : OK d {seed} := by simpa [OK]
  have x : success d 1 = {{seed}} := by
    ext I
    rw [succMem,mem_singleton]
    exact ⟨fun y => y.1.1.uniq rootMain ((oneKey y.1.1 y.1.2).trans
      (oneKey rootMain rfl).symm),by rintro rfl;exact ⟨⟨rootMain,rfl⟩,o⟩⟩
  rw [stepPack d 0,x,card_singleton]
  simp [pack,forest]

def stop (d : Node → Prop) (n : ℕ) :=
  (if n ≤ 2 then 1 else if n = 3 then 5 else 50) ≤ (miss d n).card
def runs (d : Node → Prop) (n : ℕ) := ∀ i, 2 ≤ i → i < n → ¬ stop d i
lemma runs.down (h : runs d n) (l : j ≤ n) : runs d j := fun _ y z => h _ y (by omega)
lemma chooseStop (d : Node → Prop) (l : 2 ≤ n) : ∃ j, 2 ≤ j ∧ j ≤ n ∧ runs d j ∧ (j=n ∨ stop d j) := by
  induction n,l using Nat.le_induction with
  | base => exact ⟨2,le_rfl,le_rfl,fun _ _ _ => by omega,.inl rfl⟩
  | succ n l ih =>
    obtain ⟨j,t,v,h,y⟩ := ih
    by_cases z : stop d j
    · exact ⟨j,t,by omega,h,.inr z⟩
    have := y.resolve_right z
    exact ⟨n+1,by omega,le_rfl,fun i a b => by
      by_cases e : i=j
      · rwa [e]
      exact h i a (by omega),.inl rfl⟩

lemma smallRows (h : d seed) (t : runs d n) (l : 3 ≤ n) :
    (success d 2).card = 2 ∧ (pack d 2).card = 3 ∧ (query d 3).card = 12 := by
  have s := start h
  have v := t 2 le_rfl (by omega)
  rw [stop,ite_eq_left le_rfl] at v
  have top (j : ℕ) (o : 1 ≤ j) : (query d j).card ≤ Rec.f j 1 := by
    rw [← countF o];exact card_le_card (filter_subset _ _)
  have u := top 2 (by decide)
  have w := top 3 (by decide)
  change (query d 2).card ≤ 2 at u
  change (query d 3).card ≤ 12 at w
  have := growth d 1
  have := growth d 2
  have := partitionQ d 2
  have := stepPack d 1
  norm_num at *
  have z := congrArg card v
  rw [card_empty] at z
  omega

lemma largeRows (h : d seed) (t : runs d (j+1)) (l : 3 ≤ j) :
    (3 = j ∧ 8 ≤ (success d j).card ∧ 11 ≤ (pack d j).card) ∨
    (4 ≤ j ∧ 4*j+15 ≤ (success d j).card) := by
  induction j,l using Nat.le_induction with
  | base =>
    have := smallRows h t (by decide)
    have y := t 3 (by decide) (by decide)
    simp [stop] at y
    have := partitionQ d 3
    have := stepPack d 2
    norm_num at *
    omega
  | succ j l ih =>
    have z := ih (t.down (by omega))
    have y := t (j+1) (by omega) (by omega)
    rw [stop,ite_eq_right (by omega),ite_eq_right (by omega)] at y
    have b := growth d j
    have a := Nat.mul_le_mul_left (success d j).card (show 10 ≤ 4*j-2 by omega)
    have := partitionQ d (j+1)
    right;omega

end
end BES.Tree
end
