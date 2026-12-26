module
public import Statement
@[expose] public section
namespace BES.Rec
open Finset Filter Topology
def f (j m : ℕ) := (rows j)[m]?.getD 0
def A (j : ℕ) := 8^(j-1) * (j-1).factorial

lemma rule (j m : ℕ) (pos : 1 ≤ j) :
    f (j+1) (m+1) =
    if m ≤ j then (n0 j m * f j m + n1 j (m+1) * f j (m+1) +
        n2 (m+2) * f j (m+2)) / (m+1) else 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  by_cases h : m ≤ j+1
  · have h' : m < j+2 := by omega
    rw [ite_eq_left h]
    unfold f
    rw [rows]
    simp [h',incoming]
  · have h' : ¬ m < j+2 := by omega
    rw [ite_eq_right h]
    unfold f
    rw [rows]
    simp [h']

lemma growth {j : ℕ} (h : 1 ≤ j) :
    (4*j-2)*f j 1 ≤ f (j+1) 1 := by
  have eq := rule j 0 h
  have n : n1 j 1 = 4*j-2 := by unfold n1; omega
  simp only [Nat.zero_add,ite_eq_left (Nat.zero_le j),Nat.div_one,n] at eq
  omega

lemma lower (j : ℕ) (h : 1 ≤ j) : j.factorial ≤ f j 1 := by
  induction j,h using Nat.le_induction with
  | base => decide
  | succ j u ih =>
    rw [Nat.factorial_succ]
    exact (Nat.mul_le_mul (show j+1 ≤ 4*j-2 by omega) ih).trans (growth u)

lemma estimate (j m : ℕ) (h : 1 ≤ j) :
    m.factorial * f j m ≤ A j * j^m := by
  induction j,h using Nat.le_induction generalizing m with
  | base =>
    match m with
    | 0 => decide
    | 1 => decide
    | n+2 => simp [f,rows]
  | succ j pos ih =>
    cases m with
    | zero =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      simp [f,rows]
    | succ m =>
      rw [rule _ _ pos]
      split
      · rename_i h
        have a : n0 j m ≤ 2*j*j := by
          unfold n0 M
          omega
        have b : n1 j (m+1) ≤ 2*(m+1)*(2*j) := by
          unfold n1
          exact Nat.mul_le_mul_left _ (by omega)
        have c : n2 (m+2) = 2*(m+2)*(m+1) := by simp [n2]
        have a0 : m.factorial * (n0 j m * f j m) ≤ 2*j*A j*j^(m+1) := by
          calc
            _ = n0 j m * (m.factorial * f j m) := by ring
            _ ≤ (2*j*j) * (A j * j^m) := Nat.mul_le_mul a (ih m)
            _ = _ := by ring
        have a1 : m.factorial * (n1 j (m+1) * f j (m+1)) ≤ 4*j*A j*j^(m+1) := by
          calc
            _ ≤ m.factorial * (2*(m+1)*(2*j)*f j (m+1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ b)
            _ = 4*j*((m+1).factorial * f j (m+1)) := by rw [Nat.factorial_succ];ring
            _ ≤ 4*j*(A j*j^(m+1)) := Nat.mul_le_mul_left _ (ih _)
            _ = _ := by ring
        have a2 : m.factorial * (n2 (m+2)*f j (m+2)) ≤ 2*j*A j*j^(m+1) := by
          calc
            _ = 2*((m+2).factorial * f j (m+2)) := by
              rw [c,Nat.factorial_succ,Nat.factorial_succ];ring
            _ ≤ 2*(A j*j^(m+2)) := Nat.mul_le_mul_left _ (ih _)
            _ = _ := by ring
        have next : A (j+1) = 8*j*A j := by
          unfold A
          rw [Nat.add_sub_cancel]
          conv => lhs; rw [← Nat.sub_add_cancel pos,pow_succ,Nat.factorial_succ]
          rw [Nat.sub_add_cancel pos];ring
        rw [Nat.factorial_succ,mul_comm (m+1),mul_assoc]
        refine (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)).trans ?_
        rw [mul_add,mul_add]
        refine (Nat.add_le_add (Nat.add_le_add a0 a1) a2).trans ?_
        rw [next]
        calc
          _ = 8*j*A j*j^(m+1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      · simp

lemma upper (j : ℕ) (h : 1 ≤ j) : f j 1 ≤ 8^(j-1)*j.factorial := by
  have z := estimate j 1 h
  simp only [Nat.factorial_one,one_mul,pow_one,A] at z
  apply z.trans
  rw [mul_assoc,mul_comm (j-1).factorial]
  have eq := Nat.factorial_succ (j-1)
  rw [Nat.sub_add_cancel h] at eq
  exact le_of_eq (by rw [← eq])

def cumulative (r : ℕ) := (column r).sum
lemma step (r : ℕ) : cumulative (r+1) = cumulative r + f (r+1) 1 := by
  simp [cumulative,column,List.range_succ,f]

theorem bounds (r : ℕ) (h : 1 ≤ r) :
    r.factorial ≤ cumulative r ∧ cumulative r ≤ r * (8^(r-1)*r.factorial) := by
  induction r,h using Nat.le_induction with
  | base => decide
  | succ r pos ih =>
    rw [step]
    have inc : 8^(r-1)*r.factorial ≤ 8^(r+1-1)*(r+1).factorial :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.factorial_le (by omega))
    constructor
    · exact (lower _ (by omega)).trans (Nat.le_add_left _ _)
    · rw [Nat.succ_mul]
      exact Nat.add_le_add (ih.2.trans (Nat.mul_le_mul_left _ inc)) (upper _ (by omega))
#print axioms rule
#print axioms lower
#print axioms estimate
#print axioms upper
#print axioms bounds
end BES.Rec
end
