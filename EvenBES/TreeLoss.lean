module
public import TreeRec
@[expose] public section
namespace BES.Tree
open Finset
open scoped Classical
noncomputable section
variable {I J K B S T H : Shape} {p q r : Node} {i j l n m : ℕ}

def main (I : Shape) := Good I ∧ (leaves I).card = 1
def forest : ℕ → Finset Shape
 | 0 => ∅
 | r+1 => forest r ∪ state ∅ (r+1) 1
lemma st : I ∈ state ∅ j 1 ↔ main I ∧ I.card = j := by
  simp only [state,mem_filter,abv,live,sdiff_empty,empty_subset,main]
  tauto
lemma main.pos (x : main I) : 1 ≤ I.card := x.2 ▸
  (show (leaves I).card ≤ I.card from card_le_card (filter_subset _ _))
lemma fstMem : I ∈ forest n ↔ main I ∧ I.card ≤ n := by
  induction n with
  | zero =>
    rw [forest]
    exact ⟨by simp,fun h => by have := h.1.pos;omega⟩
  | succ n ih =>
    rw [forest,mem_union,ih,st]
    constructor
    · rintro (⟨g,l⟩|⟨g,l⟩) <;> exact ⟨g,by omega⟩
    rintro ⟨g,l⟩
    exact (Nat.lt_or_eq_of_le l).imp (fun e => ⟨g,by omega⟩) (fun e => ⟨g,e⟩)
lemma sep (n : ℕ) : Disjoint (forest n) (state ∅ (n+1) 1) :=
  disjoint_left.mpr fun _ h u => by have := (fstMem.mp h).2;have := (st.mp u).2;omega
lemma forestSize (n : ℕ) : (forest n).card = Rec.cumulative n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [forest,card_union_of_disjoint (sep n),ih,Rec.step,← countF (by omega : 1 ≤ n+1)]
    rfl

lemma advanceScaled (j w v : ℕ) (l : 3 ≤ j)
    (x : v ≤ w * Rec.f j 1) (y : v*M j ≤ w * Rec.f (j+1) 1) :
    v ≤ w*Rec.f (j+1) 1 ∧ v*M (j+1) ≤ w * Rec.f (j+2) 1 := by
  have grow (n : ℕ) (h : 3 ≤ n) : 2*(w*Rec.f n 1) ≤ w*Rec.f (n+1) 1 := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (by omega : 2 ≤ 4*n-2)).trans (Rec.growth (by omega)))
  have z := Mstep j
  have e : M j + j = 2*j*j+1 := Nat.sub_add_cancel (mpos _)
  have k : 0 ≤ (j-3:ℕ) := by omega
  have t := Nat.mul_le_mul_left j l
  have d : M (j+1) ≤ 2*M j := by nlinarith
  have s := Nat.mul_le_mul_left v d
  rw [mul_left_comm v 2] at s
  have := grow j l
  have := grow (j+1) (by omega)
  change 2*(w*Rec.f (j+1) 1) ≤ w*Rec.f (j+2) 1 at this
  constructor <;> omega

lemma advance (j w : ℕ) (l : 3 ≤ j)
    (x : 150 ≤ w * Rec.f j 1) (y : 150*M j ≤ w * Rec.f (j+1) 1) :
    150 ≤ w*Rec.f (j+1) 1 ∧ 150*M (j+1) ≤ w * Rec.f (j+2) 1 :=
  advanceScaled j w 150 l x y

def charge (j : ℕ) := if j ≤ 2 then 150 else if j = 3 then 30 else 3
set_option maxHeartbeats 2000000 in
lemma rates (h : 3 ≤ j) :
    150 ≤ charge j * Rec.f j 1 ∧ 150*M j ≤ charge j * Rec.f (j+1) 1 := by
  by_cases e : j = 3
  · subst j;decide +kernel
  rw [charge,ite_eq_right (by omega),ite_eq_right e]
  induction j, (show 4 ≤ j by omega) using Nat.le_induction with
  | base => decide +kernel
  | succ j l ih =>
    have y := ih (by omega) (by omega)
    exact advance j 3 (by omega) y.1 y.2

def descendants (B : Shape) (n : ℕ) := (forest n).filter (B ⊆ ·)
lemma sliceScaled (g : Good B) (h : 3 ≤ B.card) {v w : ℕ}
    (x : v ≤ w * Rec.f B.card 1) (y : v*M B.card ≤ w * Rec.f (B.card+1) 1) :
    v*((state ∅ (j+1) 1).filter (B ⊆ ·)).card ≤ w * Rec.f (j+1) 1 := by
  by_cases l : B.card < j+1
  · have s : (state ∅ (j+1) 1).filter (B ⊆ ·) ⊆ state B (j+1) 1 := by
      intro I m
      obtain ⟨vv,u⟩ := mem_filter.mp m
      obtain ⟨⟨a,c⟩,e⟩ := st.mp vv
      refine mem_filter.mpr ⟨abv.mpr ⟨⟨a,e⟩,u⟩,?_⟩
      obtain ⟨p,w,z⟩ := extraLeaf a g ⟨u,fun d => by have := card_le_card d;omega⟩
      have := card_pos.mpr (show (live B I).Nonempty from ⟨p,mem_sdiff.mpr ⟨w,z⟩⟩)
      have := card_le_card (show live B I ⊆ leaves I from sdiff_subset)
      omega
    have r := comparison g (by omega) l 1
    have t : 0 < Rec.f (B.card+1) 1 := lt_of_lt_of_le (Nat.factorial_pos _) (Rec.lower _ (by omega))
    apply Nat.le_of_mul_le_mul_right _ t
    calc
      _ ≤ v*(N B (j+1) 1 * Rec.f (B.card+1) 1) := by
        rw [← mul_assoc];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_card s))
      _ ≤ v*(M B.card * Rec.f (j+1) 1) := Nat.mul_le_mul_left _ r
      _ ≤ _ := by rw [← mul_assoc];exact (Nat.mul_le_mul_right (Rec.f (j+1) 1) y).trans_eq (by ring)
  by_cases e : B.card = j+1
  · have z : (state ∅ (j+1) 1).filter (B ⊆ ·) ⊆ {B} := by
      intro I m
      obtain ⟨vv,u⟩ := mem_filter.mp m
      exact mem_singleton.mpr (eq_of_subset_of_card_le u (by rw [(st.mp vv).2,e])).symm
    have := card_le_card z
    rw [card_singleton] at this
    rw [← e] at this ⊢
    exact (Nat.mul_le_mul_left v this).trans (by simpa only [mul_one] using x)
  have z : (state ∅ (j+1) 1).filter (B ⊆ ·) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro I m
    have := (st.mp (mem_filter.mp m).1).2
    have := card_le_card (mem_filter.mp m).2
    omega
  rw [z,card_empty,mul_zero];omega

lemma slice (g : Good B) (h : 3 ≤ B.card) :
    150*((state ∅ (j+1) 1).filter (B ⊆ ·)).card ≤ charge B.card * Rec.f (j+1) 1 :=
  sliceScaled g h (rates h).1 (rates h).2

theorem lossScaled (g : Good B) (h : 3 ≤ B.card) {v w : ℕ}
    (x : v ≤ w * Rec.f B.card 1) (y : v*M B.card ≤ w * Rec.f (B.card+1) 1) (n : ℕ) :
    v*(descendants B n).card ≤ w * Rec.cumulative n := by
  induction n with
  | zero => simp [descendants,forest]
  | succ n ih =>
    rw [descendants,forest,filter_union,Rec.step,mul_add]
    exact le_trans (Nat.mul_le_mul_left v (card_union_le _ _)) (by
      rw [mul_add];exact Nat.add_le_add ih (sliceScaled g h x y))

theorem loss (g : Good B) (h : 3 ≤ B.card) (n : ℕ) :
    150*(descendants B n).card ≤ charge B.card * Rec.cumulative n :=
  lossScaled g h (rates h).1 (rates h).2 n

end
end BES.Tree
end
