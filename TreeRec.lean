module
public import TreeLayer
@[expose] public section
namespace BES.Tree
open Finset
open scoped Classical
noncomputable section
variable {I J K B S T H : Shape} {p q r : Node} {i j l n m : ℕ}

lemma outFormula (h : I ∈ above B j) (l : ℕ) :
    (outs B I (l+1)).card =
      (if (live B I).card = l then n0 j l else 0) +
      (if (live B I).card = l+1 then n1 j (l+1) else 0) +
      (if (live B I).card = l+2 then n2 (l+2) else 0) := by
  obtain ⟨⟨g,c⟩,s⟩ := abv.mp h
  have d := degrees g (show live B I ⊆ leaves I from sdiff_subset)
  rw [c] at d
  have eq : ∀ i, (live B I).card = l+i → outs B I (l+1) = bucket I (live B I) i := by
    intro i e
    unfold outs bucket
    apply filter_congr
    intro p y
    have := liveStep g y s
    omega
  by_cases a : (live B I).card = l
  · rw [eq 0 a,d.1,a];simp
  by_cases b : (live B I).card = l+1
  · rw [eq 1 b,d.2.1,b];simp
  by_cases e : (live B I).card = l+2
  · rw [eq 2 e,d.2.2,e];simp
  have z : outs B I (l+1) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p m
    obtain ⟨u,w⟩ := mem_filter.mp m
    have := liveStep g u s
    have := hitLe p (live B I)
    have := (legalInfo u).2.1
    omega
  simp [a,b,e,z]

theorem exactRec (B : Shape) (j l : ℕ) :
    (l+1)*N B (j+1) (l+1) =
    n0 j l*N B j l + n1 j (l+1)*N B j (l+1) + n2 (l+2)*N B j (l+2) := by
  rw [transpose,sum_congr rfl (fun _ h => outFormula h l)]
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
  unfold N state
  ring

lemma initial (g : Good B) (l : ℕ) : N B B.card l = if l = 0 then 1 else 0 := by
  have e : above B B.card = {B} := by
    ext I
    rw [abv,mem_singleton]
    exact ⟨fun h => (eq_of_subset_of_card_le h.2 h.1.2.le).symm,by rintro rfl;exact ⟨⟨g,rfl⟩,Subset.rfl⟩⟩
  have z : live B B = ∅ := sdiff_eq_empty_iff_subset.mpr (filter_subset _ _)
  by_cases y : l=0 <;> simp [N,state,e,filter_singleton,z,y,eq_comm]

lemma noZero (g : Good B) (l : B.card < j) : N B j 0 = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro I h
  obtain ⟨v,e⟩ := mem_filter.mp h
  obtain ⟨⟨a,c⟩,s⟩ := abv.mp v
  obtain ⟨p,m,n⟩ := extraLeaf a g ⟨s,fun w => by have := card_le_card w;omega⟩
  exact (card_pos.mpr (show (live B I).Nonempty from ⟨p,mem_sdiff.mpr ⟨m,n⟩⟩)).ne' e

lemma tooHigh (B : Shape) (l : j < i) : N B j i = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro I h
  obtain ⟨v,e⟩ := mem_filter.mp h
  have := card_le_card (liveSub (B:=B) (I:=I))
  have := (abv.mp v).1.2
  omega

lemma firstRow (g : Good B) (l : ℕ) : N B (B.card+1) (l+1) = if l = 0 then M B.card else 0 := by
  have y := exactRec B B.card l
  simp only [initial g,Nat.succ_ne_zero,ite_false,mul_zero,add_zero] at y
  by_cases v : l=0
  · subst l;simpa [n0,n1,n2] using y
  rw [ite_eq_right v] at y ⊢
  rw [mul_zero] at y
  exact (Nat.mul_eq_zero.mp y).resolve_left (by omega)

theorem countF (h : 1 ≤ j) (l : ℕ) : N ∅ j l = Rec.f j l := by
  induction j,h using Nat.le_induction generalizing l with
  | base =>
    match l with
    | 0 => rw [noZero Good.nil (by decide)];rfl
    | 1 => exact firstRow Good.nil 0
    | n+2 => rw [tooHigh _ (by omega)];simp [Rec.f,rows]
  | succ j pos ih =>
    cases l with
    | zero =>
      rw [noZero Good.nil (by simp)]
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simp [Rec.f,rows]
    | succ l =>
      rw [Rec.rule _ _ pos]
      split
      · rw [← ih,← ih,← ih,← exactRec,Nat.mul_div_cancel_left _ (by omega)]
      exact tooHigh _ (by omega)

theorem comparison (g : Good B) (h : 1 ≤ B.card) (l : B.card < j) (i : ℕ) :
    N B j i * Rec.f (B.card+1) 1 ≤ M B.card * Rec.f j i := by
  simp only [← countF (show 1 ≤ B.card+1 by omega),← countF (show 1 ≤ j by omega)]
  induction j,l using Nat.le_induction generalizing i with
  | base =>
    cases i with
    | zero => rw [noZero g (by omega),zero_mul];omega
    | succ i => rw [firstRow g];split
                · subst i;exact le_rfl
                simp
  | succ j pos ih =>
    cases i with
    | zero => rw [noZero g (by omega),zero_mul];omega
    | succ i =>
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < i+1)
      rw [← mul_assoc,exactRec,mul_left_comm (i+1) (M _),exactRec]
      simp only [add_mul,mul_add,mul_assoc]
      have t (a n : ℕ) := Nat.mul_le_mul_left a (ih n)
      apply Nat.add_le_add
      · apply Nat.add_le_add
        · rw [mul_left_comm (M _)]
          exact t _ _
        rw [mul_left_comm (M _)]
        exact t _ _
      rw [mul_left_comm (M _)]
      exact t _ _

end
end BES.Tree
end
