module
public import RevisionMarked
@[expose] public section
/-!
A separate extension to the counting argument of Section 4.1.
We count maximal elements OUTSIDE a fixed ideal. Nothing in the main
project imports this module or uses the conclusions derived here.
-/

namespace Inversion
open Finset BES BES.Tree BES.Revision
open scoped Classical
noncomputable section
variable {B E I T : Shape} {j h l m : ℕ}

def markedOver (B : Shape) (j h : ℕ) : Finset (Σ _ : Shape, Shape) :=
  (above B j).sigma fun J => (live B J).powersetCard h

def choicesOver (B : Shape) (j h : ℕ) : Finset (Σ _ : Shape, Shape) :=
  (above B j).sigma fun J => (legal J).powersetCard h

/-- The fixed set survives deletion. Insertion creates no new element of B. -/
theorem overBijection (B : Shape) (b : h ≤ j) :
    (markedOver B j h).card = (choicesOver B (j-h) h).card := by
  unfold markedOver choicesOver
  refine card_bij' (fun z _ => ⟨z.1 \ z.2,z.2⟩) (fun z _ => ⟨z.1 ∪ z.2,z.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨J,S⟩ w
    obtain ⟨x,y⟩ := mem_sigma.mp w
    obtain ⟨⟨g,c⟩,a⟩ := abv.mp x
    obtain ⟨s,f⟩ := mem_powersetCard.mp y
    obtain ⟨r,t⟩ := removeMarked g (s.trans sdiff_subset)
    refine mem_sigma.mpr ⟨abv.mpr ⟨⟨r,?_⟩,?_⟩,mem_powersetCard.mpr ⟨t,f⟩⟩
    · exact (card_sdiff_of_subset (s.trans liveSub)).trans (by rw [c,f])
    · exact fun _ u => mem_sdiff.mpr ⟨a u,fun v => (mem_sdiff.mp (s v)).2 u⟩
  · rintro ⟨J,S⟩ w
    obtain ⟨x,y⟩ := mem_sigma.mp w
    obtain ⟨⟨g,c⟩,a⟩ := abv.mp x
    obtain ⟨s,f⟩ := mem_powersetCard.mp y
    obtain ⟨r,t⟩ := addMarked g s
    refine mem_sigma.mpr ⟨abv.mpr ⟨⟨r,?_⟩,a.trans subset_union_left⟩,mem_powersetCard.mpr ⟨?_,f⟩⟩
    · exact (card_union_of_disjoint (legalDisjoint s)).trans (by rw [c,f,Nat.sub_add_cancel b])
    · exact fun _ u => mem_sdiff.mpr ⟨t u,fun v => (legalInfo (s u)).2.2 (a v)⟩
  · intro z w
    have s := (mem_powersetCard.mp (mem_sigma.mp w).2).1
    exact Sigma.ext (sdiff_union_of_subset (s.trans liveSub)) HEq.rfl
  · intro z w
    have s := (mem_powersetCard.mp (mem_sigma.mp w).2).1
    exact Sigma.ext (union_sdiff_cancel_right (legalDisjoint s)) HEq.rfl

/-- The number of ideals of size j containing B. -/
def totalOver (B : Shape) (j : ℕ) := (above B j).card

/-- All binomial moments, including h=0. -/
theorem overMoments (B : Shape) (b : h ≤ j) :
    (∑ l ∈ range (j+1), N B j l * l.choose h) =
      totalOver B (j-h) * (M (j-h)).choose h := by
  have e := overBijection B b
  unfold markedOver choicesOver at e
  rw [card_sigma,card_sigma] at e
  simp only [card_powersetCard] at e
  have r : ∀ I ∈ above B (j-h), (legal I).card.choose h = (M (j-h)).choose h := by
    intro I u
    obtain ⟨⟨g,c⟩,_⟩ := abv.mp u
    rw [g.num,c]
  rw [sum_congr rfl r,sum_const,smul_eq_mul] at e
  have v : ∀ J ∈ above B j, (live B J).card ∈ range (j+1) := by
    intro J u
    have l := card_le_card (liveSub (B:=B) (I:=J))
    have c := (abv.mp u).1.2
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to' (g:=fun I => (live B I).card) v (fun l => l.choose h)] at e
  simpa only [N,state,totalOver,sum_const,smul_eq_mul] using e

/-- The signed binomial kernel isolates precisely one column. -/
theorem oneColumn (hl : l ≤ j) (hm : m ≤ j) :
    (∑ t ∈ range (j-m+1), (-1:ℤ)^t * ((m+t).choose m : ℤ) * (l.choose (m+t) : ℤ)) =
      if l=m then 1 else 0 := by
  calc
    _ = (l.choose m : ℤ) *
          ∑ t ∈ range (j-m+1), (-1:ℤ)^t * ((l-m).choose t : ℤ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      have e := congrArg (fun u : ℕ => (u : ℤ))
        (Nat.choose_mul (n:=l) (k:=m+t) (s:=m) (by omega))
      rw [Nat.add_sub_cancel_left] at e
      push_cast at e
      linear_combination ((-1:ℤ)^t) * e
    _ = _ := by
      rcases lt_trichotomy l m with a|a|a
      · rw [Nat.choose_eq_zero_of_lt a,ite_eq_right a.ne]
        simp
      · subst l
        simp only [Nat.sub_self,Nat.choose_self,Nat.cast_one,one_mul,ite_true]
        rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
        · simp
        · intro i _ ne
          rw [Nat.choose_eq_zero_of_lt (show 0 < i by omega)]
          simp
      · obtain ⟨n,u⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l-m ≠ 0)
        rw [u, Int.alternating_sum_range_choose_eq_choose,
          Nat.choose_eq_zero_of_lt (show n < j-m by omega),ite_eq_right a.ne']
        simp

/-- Recover any column F_B(j,m) in integers, with no division by m. -/
theorem recover (B : Shape) (hm : m ≤ j) :
    (N B j m : ℤ) =
      ∑ t ∈ range (j-m+1), (-1:ℤ)^t * ((m+t).choose m : ℤ) *
       ((totalOver B (j-(m+t)) : ℤ) * ((M (j-(m+t))).choose (m+t) : ℤ)) := by
  calc
    _ = ∑ l ∈ range (j+1), (N B j l : ℤ) *
        ∑ t ∈ range (j-m+1), (-1:ℤ)^t * ((m+t).choose m : ℤ) * (l.choose (m+t) : ℤ) := by
      rw [sum_eq_single_of_mem m (mem_range.mpr (by omega))]
      · rw [oneColumn hm hm,ite_eq_left rfl,mul_one]
      · intro l u n
        rw [oneColumn (by have := mem_range.mp u; omega : l ≤ j) hm,ite_eq_right n,mul_zero]
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm (s:=range (j+1))]
      apply sum_congr rfl
      intro t m0
      have e := congrArg (fun n : ℕ => (n:ℤ))
        (overMoments B (by have := mem_range.mp m0; omega : m+t ≤ j))
      push_cast at e
      rw [← e,mul_sum]
      apply sum_congr rfl
      intro l _
      ring

/-- For a proper extension there is at least one maximal element outside B.
    Its zero-th column therefore gives a recurrence for the totals. -/
theorem totalStep (a : Good B) (lt : B.card < j) :
    (totalOver B j : ℤ) = ∑ t ∈ range j, (-1:ℤ)^t *
      ((totalOver B (j-(t+1)) : ℤ) * ((M (j-(t+1))).choose (t+1) : ℤ)) := by
  have e := recover B (Nat.zero_le j)
  rw [noZero a lt, sum_range_succ'] at e
  simp only [Nat.zero_add,Nat.choose_zero_right,Nat.cast_one,Nat.cast_zero,
    mul_one,Nat.sub_zero,pow_zero,one_mul,pow_succ,mul_neg_one,neg_mul,sum_neg_distrib] at e
  omega

lemma startSize (a : Good B) : totalOver B B.card = 1 := by
  have e : above B B.card = {B} := by
    ext I
    rw [abv,mem_singleton]
    exact ⟨fun h => (eq_of_subset_of_card_le h.2 h.1.2.le).symm,
      by rintro rfl;exact ⟨⟨a,rfl⟩,Subset.rfl⟩⟩
  simp [totalOver,e]

lemma beforeSize (B : Shape) (h : j < B.card) : totalOver B j = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro I u
  obtain ⟨⟨_,c⟩,z⟩ := abv.mp u
  have := card_le_card z
  omega

/-- The numbers of extensions are independent of the shape of the ideal. -/
theorem sameTotals (a : Good B) (e : Good E) (eq : B.card = E.card) (j : ℕ) :
    totalOver B j = totalOver E j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases lt_trichotomy j B.card with lo|mid|hi
    · rw [beforeSize B lo,beforeSize E (by omega)]
    · rw [mid,startSize a,eq,startSize e]
    · apply Int.ofNat_inj.mp
      rw [totalStep a hi,totalStep e (by omega)]
      apply sum_congr rfl
      intro t ht
      have := mem_range.mp ht
      rw [ih (j-(t+1)) (by omega)]

/-- This remains true when prescribing the number of new maximal elements. -/
theorem sameColumns (a : Good B) (e : Good E) (eq : B.card = E.card) (j m : ℕ) :
    N B j m = N E j m := by
  by_cases h : m ≤ j
  · apply Int.ofNat_inj.mp
    rw [recover B h,recover E h]
    apply sum_congr rfl
    intro t _
    rw [sameTotals a e eq]
  rw [tooHigh B (by omega : j < m),tooHigh E (by omega : j < m)]

theorem originalTable (a : 1 ≤ j) (hm : m ≤ j) :
    (Rec.f j m : ℤ) =
      ∑ t ∈ range (j-m+1), (-1:ℤ)^t * ((m+t).choose m : ℤ) *
       ((A (j-(m+t)) : ℤ) * ((M (j-(m+t))).choose (m+t) : ℤ)) := by
  have e : ∀ i, totalOver ∅ i = A i := by
    intro i
    simpa [totalOver,above] using totalIdeals i
  rw [← countF a,recover ∅ hm]
  simp only [e]

#print markedOver
#print axioms markedOver
#print choicesOver
#print axioms choicesOver
#print totalOver
#print axioms totalOver
#check @overBijection
#print axioms overBijection
#check @overMoments
#print axioms overMoments
#check @oneColumn
#print axioms oneColumn
#check @recover
#print axioms recover
#check @totalStep
#print axioms totalStep
#check @startSize
#print axioms startSize
#check @beforeSize
#print axioms beforeSize
#check @sameTotals
#print axioms sameTotals
#check @sameColumns
#print axioms sameColumns
#check @originalTable
#print axioms originalTable
end
end Inversion
end
