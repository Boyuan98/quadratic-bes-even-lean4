module
public import TreeRec
@[expose] public section
namespace BES.Rec
open Finset
open scoped Classical
noncomputable section
variable {n m j k r : ℕ}

/-- The loose bound used before the exact count in Section 4.1. -/
def codes (j : ℕ) := (2*j).choose (j-1) * 2^(j-1) * (2*j+3)^(j+1)
def Nr (r : ℕ) := ∑ j ∈ range r, codes (j+1)

lemma central (j : ℕ) : 2^j ≤ (2*j).choose j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h := ih.trans (Nat.choose_le_choose _ (Nat.le_succ (2*j)))
    rw [pow_succ,show 2*(j+1)=2*j+1+1 by omega,Nat.choose_succ_succ',Nat.choose_symm_half,mul_two]
    exact Nat.add_le_add h h

lemma codeBound (j : ℕ) (h : 1 ≤ j) : f j 1 ≤ codes j := by
  have e := (central (j-1)).trans (Nat.choose_le_choose _ (show 2*(j-1) ≤ 2*j by omega))
  have b : 2^(j-1)*j^j ≤ (2*j+3)^(j+1) := by
    calc
      _ ≤ 2^j*j^j := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = (2*j)^j := (mul_pow ..).symm
      _ ≤ (2*j+3)^j := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2*j+3)^(j+1) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ ≤ 8^(j-1)*j.factorial := upper j h
    _ ≤ 8^(j-1)*j^j := Nat.mul_le_mul_left _ (Nat.factorial_le_pow _)
    _ = 2^(j-1)*2^(j-1)*(2^(j-1)*j^j) := by
      rw [show (8:ℕ)=2*2*2 by decide,mul_pow,mul_pow];ring
    _ ≤ codes j := Nat.mul_le_mul (Nat.mul_le_mul_right _ e) b

theorem coarseCount (r : ℕ) : cumulative r ≤ Nr r := by
  induction r with
  | zero => simp [cumulative,column,Nr]
  | succ r ih =>
    rw [step,Nr,sum_range_succ]
    exact Nat.add_le_add ih (codeBound _ (by omega))

/-- Every division in rows beyond row one is exact, not just those
    used for the displayed numerical examples. -/
theorem exactIncoming (hj : 1 ≤ j) (hm : 1 ≤ m) :
    m*f (j+1) m = incoming j (rows j) m := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have y := Tree.exactRec ∅ j m
  rw [Tree.countF (by omega),Tree.countF hj,Tree.countF hj,Tree.countF hj] at y
  unfold incoming
  rw [Nat.succ_sub_one]
  exact y

theorem divisible (hj : 1 ≤ j) (hm : 1 ≤ m) : m ∣ incoming j (rows j) m :=
  ⟨_,(exactIncoming hj hm).symm⟩

#print axioms exactIncoming
#print axioms coarseCount

end
end BES.Rec
end
