module
public import PaperRec
@[expose] public section
namespace BES.Rec
open Finset
open scoped Classical
noncomputable section
variable {n m j k r : ℕ}

def termW (j l : ℕ) : ℝ := (f j l:ℝ) * l.factorial / (j:ℝ)^l
def W (j : ℕ) : ℝ := ∑ l ∈ range j, termW j (l+1)

lemma termW_nonneg (j m : ℕ) : 0 ≤ termW j m := by unfold termW;positivity

lemma termW_large (hj : 1 ≤ j) {l : ℕ} (h : j < l) : termW j l = 0 := by
  simp [termW,noOutside hj l (by simp;omega)]

lemma termW_step (hj : 1 ≤ j) (m : ℕ) :
    termW (j+1) (m+1) ≤ 2*j*termW j m + 4*j*termW j (m+1) + 2*j*termW j (m+2) := by
  have p : (0:ℝ) < j := by exact_mod_cast hj
  have row : (m+1)*f (j+1) (m+1) = n0 j m*f j m + n1 j (m+1)*f j (m+1) +
      n2 (m+2)*f j (m+2) := exactIncoming hj (by omega)
  have e : (f (j+1) (m+1):ℝ) * (m+1).factorial =
      ((n0 j m:ℝ)*f j m + n1 j (m+1)*f j (m+1) + n2 (m+2)*f j (m+2))*m.factorial := by
    exact_mod_cast (by rw [← row,Nat.factorial_succ];ring :
      f (j+1) (m+1) * (m+1).factorial =
      (n0 j m*f j m + n1 j (m+1)*f j (m+1) + n2 (m+2)*f j (m+2))*m.factorial)
  have a : (n0 j m:ℝ) ≤ 2*j*j := by exact_mod_cast (show n0 j m ≤ 2*j*j by unfold n0 M;omega)
  have b : (n1 j (m+1):ℝ) ≤ 2*(m+1)*(2*j) := by
    exact_mod_cast (show n1 j (m+1) ≤ 2*(m+1)*(2*j) by unfold n1;exact Nat.mul_le_mul_left _ (by omega))
  have c : (n2 (m+2):ℝ) = 2*(m+2)*(m+1) := by simp [n2]
  unfold termW
  calc
    _ ≤ (f (j+1) (m+1):ℝ)*(m+1).factorial / (j:ℝ)^(m+1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ p.le (by push_cast;linarith) _)
    _ ≤ ((2*(j:ℝ)*j)*f j m + 2*(m+1)*(2*j)*f j (m+1) +
        2*(m+2)*(m+1)*f j (m+2))*m.factorial / (j:ℝ)^(m+1) := by
      rw [e,c]
      gcongr
    _ = _ := by
      rw [Nat.factorial_succ (m+1),Nat.factorial_succ m]
      push_cast
      rw [pow_succ _ (m+1),pow_succ _ m]
      field_simp
      ring

lemma shift0 (j : ℕ) : (∑ m ∈ range (j+1), termW j m) = W j := by
  rw [sum_range_succ']
  simp [termW,zeroSlot,W]

lemma shift1 (hj : 1 ≤ j) : (∑ m ∈ range (j+1), termW j (m+1)) = W j := by
  rw [sum_range_succ,termW_large hj (by omega),add_zero,W]

lemma shift2 (hj : 1 ≤ j) : (∑ m ∈ range (j+1), termW j (m+2)) ≤ W j := by
  have e := sum_range_succ' (fun m => termW j (m+1)) (j+1)
  rw [sum_range_succ,shift1 hj,termW_large hj (by omega),add_zero] at e
  rw [e]
  exact le_add_of_nonneg_right (termW_nonneg _ _)

theorem Wstep (hj : 1 ≤ j) : W (j+1) ≤ 8*j*W j := by
  have h := sum_le_sum (s:=range (j+1)) fun m _ => termW_step hj m
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,shift0,shift1 hj] at h
  exact h.trans (by linarith [mul_le_mul_of_nonneg_left (shift2 hj) (Nat.cast_nonneg (α:=ℝ) j)])

theorem Wupper (hj : 1 ≤ j) : W j ≤ (A j:ℝ) := by
  induction j,hj using Nat.le_induction with
  | base => norm_num [W,termW,f,rows,A]
  | succ j h ih =>
    have e : A (j+1) = 8*j*A j := by
      unfold A
      rw [Nat.add_sub_cancel]
      conv => lhs; rw [← Nat.sub_add_cancel h,pow_succ,Nat.factorial_succ]
      rw [Nat.sub_add_cancel h]; ring
    apply (Wstep h).trans
    rw [e]
    push_cast
    exact mul_le_mul_of_nonneg_left ih (by positivity)

theorem Wbounds (hj : 1 ≤ j) :
    (f j 1:ℝ) ≤ j*W j ∧ j*W j ≤ (8:ℝ)^(j-1)*j.factorial := by
  have p : (0:ℝ) < j := by exact_mod_cast hj
  constructor
  · have h := single_le_sum (s:=range j) (f:=fun i => termW j (i+1))
      (fun i _ => termW_nonneg _ _) (mem_range.mpr (show 0 < j by omega))
    change termW j 1 ≤ W j at h
    rw [termW,Nat.factorial_one,Nat.cast_one,mul_one,pow_one,div_le_iff₀ p,mul_comm] at h
    exact h
  apply (mul_le_mul_of_nonneg_left (Wupper hj) p.le).trans_eq
  have e := Nat.factorial_succ (j-1)
  rw [Nat.sub_add_cancel hj] at e
  unfold A
  rw [e]
  push_cast
  ring

#print axioms Wstep
#print axioms Wbounds

end
end BES.Rec
end
