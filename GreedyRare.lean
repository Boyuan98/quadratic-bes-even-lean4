module
public import GreedyFlow
@[expose] public section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}

variable {Z : ℝ} {D₀ : Finset (Finset ι)}

def rareK (r k l : ℕ) : ℝ := ((k+1:ℕ):ℝ) * (box r (l+r*k):ℝ)
lemma rareKnn (r k l : ℕ) : 0 ≤ rareK r k l := by unfold rareK;positivity

lemma Board.Regular.rareLayer (w : H.Regular n g h) (hw : W.card ≤ l) (hm : m ≤ k)
    (u : ∀ C ∈ D₀, (H.v C \ W).card < r*m) :
    (D₀.card:ℝ)*n ≤ (base n r)^m*(box r (l+r*k):ℝ) := by
  have y := Nat.mul_le_mul_left r hm
  have a : D₀.card*n ≤ n^(r*m)*box r (l+r*k) := by
    by_cases s : r*m = 0
    · have z : D₀ = ∅ := eq_empty_of_forall_notMem (fun C c => by have := u C c;omega)
      simp [z]
    have q := w.large
    have b := w.count (W:=W) (l:=l+r*k) (a:=r*m-1) (D₀:=D₀)
      (by omega) (by omega) (fun C c => by have := u C c;omega)
    apply (Nat.mul_le_mul_right n b).trans
    rw [mul_right_comm,← pow_succ,Nat.sub_add_cancel (by omega)]
  unfold base
  rw [← pow_mul]
  exact_mod_cast a

lemma Board.Regular.rare (w : H.Regular n g h)
    (hw : W.card ≤ l) (p : 0 ≤ Z) (m : Finset ι → ℕ) (F : Finset ι → ℝ)
    (u : ∀ C ∈ D₀, m C ≤ k ∧ (H.v C \ W).card < r*m C ∧
      F C * (base n r)^(m C) ≤ Z) :
    (∑ C ∈ D₀, F C) ≤ rareK r k l * Z/n := by
  have b : ∀ C ∈ D₀, m C ∈ range (k+1) :=
    fun C c => mem_range.mpr (Nat.lt_succ_of_le (u C c).1)
  rw [← sum_fiberwise_of_maps_to b F]
  have np : 0 < (n:ℝ) := by exact_mod_cast w.pos
  have d := basePos w.pos r
  have each : ∀ i ∈ range (k+1), (∑ C ∈ D₀ with m C = i, F C) ≤ (box r (l+r*k):ℝ)*Z/n := by
    intro i a
    have s := w.rareLayer (D₀:=D₀.filter fun C => m C = i) hw (Nat.le_of_lt_succ (mem_range.mp a))
      (fun C t => by
        obtain ⟨y,e⟩ := mem_filter.mp t
        rw [← e]
        exact (u C y).2.1)
    have z : ∀ C ∈ D₀.filter (fun C => m C = i), F C ≤ Z / (base n r)^i := by
      intro C c
      obtain ⟨v,e⟩ := mem_filter.mp c
      rw [le_div_iff₀ (by positivity),← e]
      exact (u C v).2.2
    have j' := sum_le_sum z
    rw [sum_const,nsmul_eq_mul] at j'
    apply j'.trans
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) np]
    linarith only [mul_le_mul_of_nonneg_right s p]
  apply (sum_le_sum each).trans
  rw [sum_const,nsmul_eq_mul,card_range,rareK]
  exact le_of_eq (by ring)

lemma Board.Regular.singleRare (w : H.Regular n g h)
    (hw : W.card ≤ l) (u : ∀ f ∈ S, (H.pt f \ W).card < r) :
    (S.card:ℝ)*n ≤ base n r*(box r (l+r):ℝ) := by
  have p := H.rp
  have v := w.kk
  have q := w.large
  have h' := Nat.mul_le_mul_left r (show 1 ≤ k by omega)
  rw [mul_one] at h'
  have y := w.countOne (a:=r-1) (l:=l+r) (S:=S) (W:=W)
    (by omega) (by omega) (fun i t => by have := u i t;omega)
  have z := Nat.mul_le_mul_right n y
  rw [mul_right_comm,← pow_succ,Nat.sub_add_cancel p] at z
  unfold base
  exact_mod_cast z

/-- Use the occurrence bound even when some witnesses are already forced by Y. -/
lemma Cap.events (cap : Cap H n μ T) (w : 1 ≤ n) (v : 1 ≤ T)
    {P : Finset ι → Prop} (s : ∀ M, P M → Y ⊆ M ∧ B ⊆ M)
    (l : Y.card + (B \ Y).card ≤ a) :
    ((base n r)^Y.card * μ.prob P) * (base n r)^(B \ Y).card ≤ T^a := by
  have d := basePos w r
  have c : (B ∪ Y).card = Y.card+(B \ Y).card := by
    have := card_sdiff_add_card_inter B Y
    have := card_union_add_card_inter B Y
    omega
  have y : μ.prob P ≤ μ.prob (H.Ready ∅ (B ∪ Y)) := by
    apply μ.le
    intro M h
    obtain ⟨u,z⟩ := s M h
    exact ⟨union_subset z u,by simp⟩
  apply le_trans _ ((cap (B ∪ Y)).trans (pow_le_pow_right₀ v (c.le.trans l)))
  rw [mom,c,pow_add,mul_right_comm]
  exact mul_le_mul_of_nonneg_left y (by positivity)

end
end BES.Greedy
end
