module
public import GreedyLaw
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

def base (n r : ℕ) : ℝ := (n:ℝ)^r
def dt (n : ℕ) : ℝ := 1/(n:ℝ)^2

lemma basePos (u : 1 ≤ n) (r : ℕ) : 0 < base n r := by
  have : 0 < (n:ℝ) := by exact_mod_cast u
  unfold base;positivity
lemma dtPos (u : 1 ≤ n) : 0 < dt n := by
  have : 0 < (n:ℝ) := by exact_mod_cast u
  unfold dt;positivity
lemma dtLe (u : 1 ≤ n) : dt n ≤ 1 := by
  have : 1 ≤ (n:ℝ) := by exact_mod_cast u
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (one_le_pow₀ this) |>.trans (by norm_num)

def Board.put (H : Board ι r k j) (f : ι) (M : Finset ι) :=
  if H.Free M f then insert f M else M

lemma Board.Regular.mass (w : H.Regular n g h) :
    (Fintype.card ι:ℝ) * (dt n / base n r) ≤ 1 := by
  have z : (Fintype.card ι:ℝ) ≤ (n:ℝ)^(r+2) := by exact_mod_cast w.candidates
  have u := basePos w.pos r
  have e : 0 < (n:ℝ) := by exact_mod_cast w.pos
  apply (mul_le_mul_of_nonneg_right z (div_nonneg (dtPos w.pos).le u.le)).trans
  unfold dt base
  rw [pow_add]
  exact le_of_eq (by field_simp)

def Board.Regular.tick (w : H.Regular n g h) (μ : Law (Finset ι)) :=
  μ.step H.put (dt n / base n r) (div_nonneg (dtPos w.pos).le (basePos w.pos r).le) w.mass

def Board.Regular.walk (w : H.Regular n g h) : ℕ → Law (Finset ι)
  | 0 => Law.atPoint ∅
  | t+1 => w.tick (w.walk t)

lemma Board.Regular.support (w : H.Regular n g h) (u : Finset ι → ℝ) {c : ℝ}
    (h : ∀ M, H.Indep M → u M ≤ c) (t : ℕ) : (w.walk t).E u ≤ c := by
  induction t generalizing u with
  | zero => exact h ∅ (by simp [Board.Indep])
  | succ t ih =>
    let p := dt n / base n r
    have hp : 0 ≤ p := div_nonneg (dtPos w.pos).le (basePos w.pos r).le
    have g : ∀ i ∈ (univ : Finset ι), (w.walk t).E (fun M => u (H.put i M)) ≤ c := by
      intro i _
      apply ih
      intro M v
      apply h
      unfold Board.put
      split
      · exact v.add (by assumption)
      exact v
    have a := sum_le_sum g
    rw [sum_const,card_univ,nsmul_eq_mul] at a
    have y := mul_le_mul_of_nonneg_left a hp
    have z := mul_le_mul_of_nonneg_left (ih u h) (sub_nonneg.mpr w.mass)
    change p * (∑ i, (w.walk t).E (fun M => u (H.put i M))) +
      (1-(Fintype.card ι:ℝ)*p)*(w.walk t).E u ≤ c
    refine (add_le_add y z).trans ?_
    unfold p
    exact le_of_eq (by ring)

def Board.kill (H : Board ι r k j) (X : Finset ι) (f : ι) (M : Finset ι) :=
  ¬ ∀ i ∈ X, H.Free (insert f M) i

def Board.enter (H : Board ι r k j) (X Y : Finset ι) (f : ι) (M : Finset ι) :=
  f ∈ Y ∧ H.Ready (insert f X) (Y.erase f) M ∧ ¬ H.kill X f M

def Board.leave (H : Board ι r k j) (X Y : Finset ι) (f : ι) (M : Finset ι) :=
  H.Ready (insert f X) Y M ∧ H.kill X f M

lemma Board.changed (H : Board ι r k j) (X Y : Finset ι) (f : ι) (M : Finset ι) :
    flag (H.Ready X Y (H.put f M)) - flag (H.Ready X Y M) =
    flag (H.enter X Y f M) - flag (H.leave X Y f M) := by
  have d : (∀ i ∈ X, H.Free (insert f M) i) → (∀ i ∈ X, H.Free M i) :=
    fun h i u => (h i u).down (subset_insert _ _)
  by_cases v : H.Free M f
  · have z := v.out
    have q : Y ⊆ insert f M ↔ Y.erase f ⊆ M := by
      constructor
      · exact fun h _ m => (mem_insert.mp (h (mem_of_mem_erase m))).resolve_left (mem_erase.mp m).1
      intro h i m
      by_cases a : i = f
      · exact mem_insert.mpr (.inl a)
      exact mem_insert_of_mem (h (mem_erase.mpr ⟨a,m⟩))
    have u : Y ⊆ M ↔ f ∉ Y ∧ Y.erase f ⊆ M := by
      refine ⟨fun g => ⟨fun w => z (g w),(erase_subset _ _).trans g⟩,fun ⟨l,a⟩ => ?_⟩
      rwa [erase_eq_of_notMem l] at a
    rw [Board.put,ite_eq_left v]
    simp only [Board.enter,Board.leave,Board.Ready,Board.kill,forall_mem_insert,v,true_and,
      not_not,q,u,flag]
    split_ifs <;> first | ring1 | tauto
  rw [Board.put,ite_eq_right v,sub_self]
  have a : ¬ H.enter X Y f M := fun e => v (e.2.1.2 _ (mem_insert_self _ _))
  have b : ¬ H.leave X Y f M := fun e => v (e.1.2 _ (mem_insert_self _ _))
  rw [offFlag a,offFlag b,sub_self]

def mom (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) :=
  (base n r)^Y.card * μ.prob (H.Ready X Y)

def loss (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) (f : ι) :=
  (base n r)^Y.card * μ.prob (H.leave X Y f)

lemma lossNN (n : ℕ) (μ : Law (Finset ι)) (H : Board ι r k j) (X Y : Finset ι) (f : ι) :
    0 ≤ loss H n μ X Y f :=
  mul_nonneg (pow_nonneg (by unfold base; positivity) _) (μ.nonneg _)

end
end BES.Greedy
end
