module
public import Theorem91
@[expose] public section
namespace BES.Nine
open Finset Block Incidence Six LinkCount External
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q : Finset α}
variable {d m i j k n : ℕ} {b u : Pack α} {I E : Finset (Pack α)}
variable {c r l : ℝ}

-- The linear part of the increment alone suffices.
lemma chooseGrowth (n d : ℕ) : n.choose 2 + n*d ≤ (n+d).choose 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,Nat.choose_succ_succ, Nat.mul_succ]
    simp only [Nat.choose_one_right]
    change n.choose 2 + (n*d+n) ≤ n+d+(n+d).choose 2
    omega

lemma growth (hd : 6 ≤ d) (hc : c ≤ 3) (hr : r ≤ 1/5) (hn : 3 ≤ n) :
    2*c*d < (1-r) * ((capacity d (n+2):ℝ) - (capacity d n:ℝ)) := by
  have x : 2 ≤ half n := by unfold half;omega
  have e : capacity d n + (d * half n + 2)*d ≤ capacity d (n+2) := by
    unfold capacity
    rw [ite_eq_right (show n ≠ 2 by omega),ite_eq_right (show n+2 ≠ 2 by omega),
      show half (n+2) = half n + 1 by unfold half;omega, Nat.mul_succ,add_right_comm (d*half n) d 2,
      add_zero,add_zero]
    exact chooseGrowth _ _
  have y := (Nat.mul_le_mul_left d x)
  have b := (Nat.add_le_add_left (Nat.mul_le_mul_right d (show 14 ≤ d*half n+2 by omega))
    (capacity d n)).trans e
  have diff : (14:ℝ)*d ≤ ((capacity d (n+2):ℝ) - (capacity d n:ℝ)) := by
    rw [le_sub_iff_add_le'];exact_mod_cast b
  have pos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have l := mul_le_mul_of_nonneg_left diff (show 0 ≤ 1-r by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hc pos.le,mul_le_mul_of_nonneg_right hr pos.le]

def Check (d : ℕ) (c r l : ℝ) (n : ℕ) :=
  c * (d*n:ℕ) ≤ (1-r) * ((capacity d n:ℝ) - l) - 1
theorem threeChecks (hd : 6 ≤ d) (p : 0 < c) (hc : c ≤ 3) (hr : r ≤ 1/5)
    (a : Check d c r l 1) (b : Check d c r l 2) (e : Check d c r l 4) :
    Five d c r l := by
  intro n hn
  change Check d c r l n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl|rfl|rfl|rfl|g
    · exact a
    · exact b
    · apply le_trans _ e
      apply mul_le_mul_of_nonneg_left _ p.le
      exact_mod_cast Nat.mul_le_mul_left d (by decide : 3 ≤ 4)
    · exact e
    obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
    have y := ih j (by omega) (by omega)
    have z := growth hd hc hr (n:=j) (by omega)
    unfold Check at y ⊢
    push_cast at y ⊢
    linarith

theorem params93 (hm : 1 ≤ m) : Params 6 m (165/61) 0 5 := by
  refine ⟨by decide,hm,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  apply threeChecks (by decide) (by norm_num) (by norm_num) (by norm_num)
  · rw [Check,show capacity 6 1 = 28 by decide];norm_num
  · rw [Check,show capacity 6 2 = 40 by decide];norm_num
  · rw [Check,show capacity 6 4 = 91 by decide];norm_num

theorem params94 (hm : 1 ≤ m) (p : 0 < c) (hc : c ≤ 3) : Params 12 m c (1/5) 22 := by
  refine ⟨by decide,hm,p,by norm_num,by norm_num,by norm_num,?_⟩
  apply threeChecks (by decide) p hc le_rfl
  · rw [Check,show capacity 12 1 = 91 by decide];norm_num;linarith
  · rw [Check,show capacity 12 2 = 115 by decide];norm_num;linarith
  · rw [Check,show capacity 12 4 = 325 by decide];norm_num;linarith

end
end BES.Nine
end
