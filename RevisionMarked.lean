module
public import Paper
public import Mathlib.Data.Nat.Choose.Sum
@[expose] public section
/-!
An additional double count for Section 4.1, using the actual finite ideals
of the original project. A_0 = 1 counts the empty ideal. It is not F(0,0),
which is set to zero as a sentinel in the paper theorem.
-/
namespace BES.Revision
open Finset BES.Tree
open scoped Classical
noncomputable section

variable {I T : Shape} {j h : ℕ}

/-- Delete any chosen subset of the maximal diamonds simultaneously. -/
lemma removeMarked (g : Good I) (s : T ⊆ leaves I) :
    Good (I \ T) ∧ T ⊆ legal (I \ T) := by
  have u := away g s
  refine ⟨closed g sdiff_subset ((monoV sdiff_subset).trans u), ?_⟩
  intro p m
  have a := s m
  have e : I \ T ⊆ I.erase p := by
    intro q w
    obtain ⟨v,n⟩ := mem_sdiff.mp w
    exact mem_erase.mpr ⟨fun b => n (b.symm ▸ m),v⟩
  exact down (eraseLeaf g a).2 e fun x t => u (mem_biUnion.mpr ⟨p,(mem_filter.mp a).1,t⟩)

/-- Add any set of different legal attachment pairs. -/
lemma addGood (g : Good I) (s : T ⊆ legal I) : Good (I ∪ T) := by
  induction T using Finset.induction_on with
  | empty => simpa
  | @insert p T n ih =>
    have e := s (mem_insert_self p T)
    have a := ih ((subset_insert p T).trans s)
    rw [union_insert]
    exact a.step (up e subset_union_left (fun w => n ((mem_union.mp w).resolve_left
      (legalInfo e).2.2)) a)

lemma addMarked (g : Good I) (s : T ⊆ legal I) :
    Good (I ∪ T) ∧ T ⊆ leaves (I ∪ T) := by
  refine ⟨addGood g s, ?_⟩
  intro p m
  have e := s m
  have a := addGood g ((erase_subset p T).trans s)
  have n : p ∉ I ∪ T.erase p := fun u => (notMem_erase p T)
    ((mem_union.mp u).resolve_left (legalInfo e).2.2)
  have l := freshLeaf a (up e subset_union_left n a)
  rwa [← union_insert,insert_erase m] at l

def marked (j h : ℕ) : Finset (Σ _ : Shape, Shape) :=
  (level j).sigma fun J => (leaves J).powersetCard h

def choices (j h : ℕ) : Finset (Σ _ : Shape, Shape) :=
  (level j).sigma fun J => (legal J).powersetCard h

lemma legalDisjoint (s : T ⊆ legal I) : Disjoint I T :=
  disjoint_right.mpr fun _ m => (legalInfo (s m)).2.2

theorem markedBijection (b : h ≤ j) :
    (marked j h).card = (choices (j-h) h).card := by
  unfold marked choices
  refine card_bij' (fun z _ => ⟨z.1 \ z.2,z.2⟩) (fun z _ => ⟨z.1 ∪ z.2,z.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨J,S⟩ w
    obtain ⟨x,y⟩ := mem_sigma.mp w
    obtain ⟨g,c⟩ := lev.mp x
    obtain ⟨s,f⟩ := mem_powersetCard.mp y
    obtain ⟨r,t⟩ := removeMarked g s
    refine mem_sigma.mpr ⟨lev.mpr ⟨r,?_⟩,mem_powersetCard.mpr ⟨t,f⟩⟩
    exact (card_sdiff_of_subset (s.trans (filter_subset _ _))).trans (by rw [c,f])
  · rintro ⟨J,S⟩ w
    obtain ⟨x,y⟩ := mem_sigma.mp w
    obtain ⟨g,c⟩ := lev.mp x
    obtain ⟨s,f⟩ := mem_powersetCard.mp y
    obtain ⟨r,t⟩ := addMarked g s
    refine mem_sigma.mpr ⟨lev.mpr ⟨r,?_⟩,mem_powersetCard.mpr ⟨t,f⟩⟩
    exact (card_union_of_disjoint (legalDisjoint s)).trans (by rw [c,f,Nat.sub_add_cancel b])
  · intro z w
    have s := (mem_powersetCard.mp (mem_sigma.mp w).2).1
    exact Sigma.ext (sdiff_union_of_subset (s.trans (filter_subset _ _))) HEq.rfl
  · intro z w
    have s := (mem_powersetCard.mp (mem_sigma.mp w).2).1
    exact Sigma.ext (union_sdiff_cancel_right (legalDisjoint s)) HEq.rfl

lemma byLeaves (j : ℕ) (a : 1 ≤ j) (f : ℕ → ℕ) :
    (∑ J ∈ level j, f (leaves J).card) =
      ∑ l ∈ range (j+1), Rec.f j l * f l := by
  have v : ∀ J ∈ level j, (leaves J).card ∈ range (j+1) := by
    intro J u
    have l : (leaves J).card ≤ J.card := card_le_card (filter_subset _ _)
    have c := (lev.mp u).2
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to' (g:=fun I => (leaves I).card) v f]
  apply sum_congr rfl
  intro l _
  rw [sum_const,smul_eq_mul,← countF a]
  simp [N,state,above,live]

def A (j : ℕ) : ℕ := if j = 0 then 1 else ∑ l ∈ range (j+1), Rec.f j l

lemma totalIdeals (j : ℕ) : (level j).card = A j := by
  by_cases z : j = 0
  · simp [z,A,level]
  simpa [A,z] using byLeaves j (by omega) (fun _ => 1)

theorem markedMaxima (a : 1 ≤ j) (b : h ≤ j) :
    (∑ l ∈ range (j+1), Rec.f j l * l.choose h) =
      A (j-h) * (M (j-h)).choose h := by
  have e := markedBijection b
  unfold marked choices at e
  rw [card_sigma,card_sigma] at e
  simp only [card_powersetCard] at e
  have r : ∀ I ∈ level (j-h), (legal I).card.choose h = (M (j-h)).choose h := by
    intro I u
    obtain ⟨g,c⟩ := lev.mp u
    rw [g.num,c]
  rw [sum_congr rfl r,sum_const,smul_eq_mul,totalIdeals] at e
  exact (byLeaves j a (fun l => l.choose h)).symm.trans e

/-- For the two division-free sums below, the actual number marked is t+1. -/
def term (j t : ℕ) : ℤ :=
  (A (j-(t+1)) : ℤ) * ((M (j-(t+1))).choose (t+1) : ℤ)

lemma interchange (a : 1 ≤ j) (v : ℕ → ℤ) :
    (∑ t ∈ range j, v t * term j t) =
    ∑ l ∈ range (j+1), (Rec.f j l : ℤ) *
      ∑ t ∈ range j, v t * (l.choose (t+1) : ℤ) := by
  simp only [mul_sum]
  rw [sum_comm (s := range (j+1))]
  apply sum_congr rfl
  intro t m
  have eq := congrArg (fun n : ℕ => (n : ℤ))
    (markedMaxima (h:=t+1) a (mem_range.mp m))
  push_cast at eq
  unfold term
  rw [← eq, mul_sum]
  apply sum_congr rfl
  intro l _
  ring

lemma altFirst (n : ℕ) (size : n+1 ≤ j) :
    (∑ t ∈ range j, (-1:ℤ)^t * ((n+1).choose (t+1) : ℤ)) = 1 := by
  have e := Int.alternating_sum_range_choose_eq_choose (n:=n) (m:=j)
  rw [sum_range_succ',Nat.choose_eq_zero_of_lt size] at e
  simp only [pow_succ, mul_neg_one, neg_mul, sum_neg_distrib, pow_zero,
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, mul_zero] at e
  omega

lemma altSecond (n : ℕ) (size : n+1 ≤ j) :
    (∑ t ∈ range j, (-1:ℤ)^t * (↑t+1) * ((n+1).choose (t+1) : ℤ)) =
    if n = 0 then 1 else 0 := by
  calc
    _ = ((n:ℤ)+1) * ∑ t ∈ range j, (-1:ℤ)^t * (n.choose t : ℤ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      have e := congrArg (fun r : ℕ => (r : ℤ)) (Nat.add_one_mul_choose_eq n t)
      push_cast at e
      linear_combination -((-1:ℤ)^t) * e
    _ = _ := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      cases n with
      | zero =>
        rw [sum_range_succ']
        simp [Nat.choose]
      | succ n =>
        rw [Int.alternating_sum_range_choose_eq_choose,
          Nat.choose_eq_zero_of_lt (show n < m by omega)]
        simp

theorem divisionFreeA (a : 1 ≤ j) :
    (A j : ℤ) = ∑ t ∈ range j, (-1:ℤ)^t * term j t := by
  rw [interchange a,A,ite_eq_right (by omega : j ≠ 0),Nat.cast_sum]
  apply sum_congr rfl
  intro l m
  have le := mem_range.mp m
  cases l with
  | zero =>
    rw [← countF a, noZero Good.nil (by simp; omega)]
    simp
  | succ n =>
    rw [altFirst n (by omega),mul_one]

theorem divisionFreeF (a : 1 ≤ j) :
    (Rec.f j 1 : ℤ) = ∑ t ∈ range j, (-1:ℤ)^t * (↑t+1) * term j t := by
  rw [interchange a (fun t => (-1:ℤ)^t * (↑t+1)),sum_eq_single_of_mem 1
    (mem_range.mpr (show 1 < j+1 by omega))]
  · rw [altSecond 0 a]
    simp
  intro l m ne
  have le := mem_range.mp m
  cases l with
  | zero =>
    rw [← countF a, noZero Good.nil (by simp; omega)]
    simp
  | succ n =>
    rw [altSecond n (by omega),ite_eq_right (by omega : n ≠ 0),mul_zero]

section Standalone
open Filter Topology

/-- The two entries are the total number of ideals and the number of
    principal ideals. The empty ideal is counted only in the first entry. -/
def columns (j : ℕ) : ℤ × ℤ := (A j, Rec.f j 1)

/-- The coefficient multiplies the first entry at j - (t+1). -/
def contribution (v : ℕ → ℤ × ℤ) (j t : ℕ) : ℤ :=
  (-1:ℤ)^t * (v (j-(t+1))).1 * ((M (j-(t+1))).choose (t+1) : ℤ)

def counts (v : ℕ → ℤ × ℤ) : Prop :=
  v 0 = (1,0) ∧ ∀ j, 1 ≤ j →
    v j = (∑ t ∈ range j, contribution v j t,
           ∑ t ∈ range j, (↑t+1) * contribution v j t)

theorem actualCounts : counts columns := by
  refine ⟨rfl, fun j a => ?_⟩
  apply Prod.ext
  · change (A j:ℤ) = _
    rw [divisionFreeA a]
    apply sum_congr rfl
    intro t _
    simp only [contribution,columns,term,mul_assoc]
  · change (Rec.f j 1:ℤ) = _
    rw [divisionFreeF a]
    apply sum_congr rfl
    intro t _
    simp only [contribution,columns,term]
    ring

theorem countsUnique {v : ℕ → ℤ × ℤ} (hv : counts v) : v = columns := by
  funext j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases e : j=0
    · subst j
      exact hv.1.trans actualCounts.1.symm
    have a : 1 ≤ j := by omega
    have common (t : ℕ) (b : t ∈ range j) :
        contribution v j t = contribution columns j t := by
      have := mem_range.mp b
      rw [contribution,contribution,ih _ (by omega : j-(t+1)<j)]
    rw [hv.2 j a,actualCounts.2 j a]
    exact Prod.ext (sum_congr rfl common)
      (sum_congr rfl fun (t : ℕ) b => congrArg (fun z : ℤ => (↑t+1 : ℤ) * z) (common t b))

end Standalone
end
end BES.Revision
end
