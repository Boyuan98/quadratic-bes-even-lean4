module
public import RevisionReturnCounts
@[expose] public section
/-!
The 97-unit budget of Lemma 8.3. This proof bounds even the score
that pays 26 on an extendible mark of a three-edge component. It
uses the same geometric argument as the 450-unit budget.
-/
namespace BES.Revision.Return
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine Ten
open BES.Revision.Blocks
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y H M P L : Fam α}
  {p q r : Finset α} {i j n m b : ℕ} {C E : Finset (Fam α)}
  {l v : Finset α → Prop} {w : Finset α → ℕ}

def twoLocksAt (L : Fam α) (p : Finset α) := (locks (mark L p)).card = 2

lemma splitFees (L : Fam α) (C E : Finset (Fam α)) {i : ℕ}
    {j₀ r₀ : Finset α → Prop} (h : one L E j₀ r₀ p) :
    fee (used L C E p) i + fee (oddEnd L C E p) i =
      fee (kept L C E j₀ r₀ p) i + fee (sent L C E j₀ r₀ p) i := by
  simp only [kept,sent,h,true_and]

set_option maxHeartbeats 1250000

lemma contactI (f : Frame G M L C E) (x : A ∈ C) (u : p ∈ allP A) :
    let j₀ : Finset α → Prop := fun _ => True
    let r₀ := twoLocksAt L
    aCost L C E p ≤ fee (single L E p) 31 + fee (full C E p) 31 +
      fee (part C E p) (if cnt (allP A) (Long L) = 0 then 10 else 12) +
      fee (kept L C E j₀ r₀ p) 14 + fee (sent L C E j₀ r₀ p) 14 +
      fee (tiny L E j₀ r₀ p) 1 + fee (extended L E j₀ p) 26 + fee (Long L p) 2 := by
  dsimp only
  rcases Eight.kinds f x u with z|⟨s,h⟩|⟨y,h⟩|⟨b,h,k⟩|⟨g,_⟩|⟨t,h⟩
  · omega
  · rw [show fee (single L E p) 31 = 31 from ite_eq_left s]
    omega
  · rw [show fee (full C E p) 31 = 31 from ite_eq_left y]
    omega
  · rw [show fee (part C E p) (if cnt (allP A) (Long L) = 0 then 10 else 12) = (if cnt (allP A) (Long L) = 0 then 10 else 12) from ite_eq_left b]
    by_cases e : cnt (allP A) (Long L) = 0
    · have := k fun z => (positive u z).ne' e
      rw [ite_eq_left e]
      omega
    rw [ite_eq_right e]
    omega
  · have no := mt (noTwo f x u) (freeShadow f.clean g.2.1 g.2.2 (.inl rfl))
    rw [activeCost f x u g,price,ite_eq_right no]
    by_cases e : Ext L (mark L p) 5
    · rw [ite_eq_left e]
      have t : extended L E (fun _ => True) p := ⟨⟨g,trivial⟩,e⟩
      rw [show fee (extended L E (fun _ => True) p) 26 = 26 from ite_eq_left t]
      omega
    rw [ite_eq_right e]
    by_cases k : (locks (mark L p)).card = 2
    · have t : one L E (fun _ => True) (twoLocksAt L) p := ⟨⟨⟨g,trivial⟩,e⟩,k⟩
      have b := splitBound (C:=C) ⟨A,x,u⟩ g
      rw [splitFees _ _ _ t] at b
      rw [ite_eq_left k]
      omega
    have t : tiny L E (fun _ => True) (twoLocksAt L) p := ⟨⟨⟨g,trivial⟩,e⟩,k⟩
    rw [ite_eq_right k,show fee (tiny L E (fun _ => True) (twoLocksAt L) p) 1 = 1 from ite_eq_left t]
    omega
  rw [show fee (Long L p) 2 = 2 from ite_eq_left t]
  omega

theorem fourBudgetI (f : Frame G M L C E) (x : A ∈ C) :
    ∑ p ∈ allP A, aBill L C E A p ≤ 194 := by
  have sums := sum_le_sum (s:=allP A) fun _ u => contactI f x u
  simp only [sum_add_distrib,sumFee] at sums
  have h := restrictions (x₀:=part C E) (v:=fun _ => False) (l:=Long L) f x
    (fun _ => True) (twoLocksAt L) (fun _ q => q) (fun _ q => q) (fun _ _ q => q.elim)
  rw [cntZero (u:=fun _ => False) (P:=allP A) (by simp)] at h
  have a := Cost.fourI h (le_trans (cntBound (Z:=allP A) (fun _ u _ => u)) (le_of_eq (f.aa x).count))
  unfold aBill
  rw [sum_add_distrib,← mul_sum,sumFee]
  by_cases z : cnt (allP A) (Long L) = 0
  · rw [ite_eq_left z] at sums a;omega
  rw [ite_eq_right z] at sums a;omega

end
end BES.Revision.Return
end
