module
public import GreedyDirty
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

structure Aim where
  z : ℝ
  w : ℝ
  v : ℝ

structure Aim.Unit (a : Aim) : Prop where
  zp : 0 ≤ a.z
  wp : 0 ≤ a.w
  vp : 0 ≤ a.v
  zl : a.z ≤ 1
  wl : a.w ≤ 1
  vl : a.v ≤ 1

def Aim.val (a : Aim) (x y u : ℕ) := a.z^y*a.w^u*a.v^x

variable {G : Aim} {ε : ℝ}

lemma Aim.Unit.nn (a : G.Unit) (x y u : ℕ) : 0 ≤ G.val x y u := by
  obtain ⟨z,w,v,_⟩ := a
  unfold val; positivity
lemma Aim.Unit.le (a : G.Unit) (x y u : ℕ) : G.val x y u ≤ 1 := by
  apply (mul_le_of_le_one_right (mul_nonneg (pow_nonneg a.zp y) (pow_nonneg a.wp u))
    (pow_le_one₀ a.vp a.vl)).trans
  exact (mul_le_of_le_one_right (pow_nonneg a.zp y) (pow_le_one₀ a.wp a.wl)).trans
    (pow_le_one₀ a.zp a.zl)

def Close (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (G : Aim) (l : ℕ) (ε : ℝ) :=
  ∀ X Y, H.Test X Y → X.card + Y.card ≤ l →
    |mom H n μ X Y - G.val X.card Y.card (H.paid X).card| ≤ ε

lemma Board.Unique.approx {z : Tag ι} (a : H.Unique X Y f z B)
    (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (cl : Close H n μ G l ε) (t : H.Test (insert f X) (Y ∪ B))
    (le : (insert f X).card + (Y ∪ B).card ≤ l) :
    |fee H n μ X Y f z * (base n r)^B.card -
      G.val (insert f X).card (Y ∪ B).card (H.paid (insert f X)).card| ≤
      ε + spill r k l T/n := by
  obtain ⟨u,v⟩ := a.bounds w cap tp
    ((card_le_card (subset_insert _ _)).trans (Nat.le_of_add_right_le le)) (Nat.le_of_add_left_le le)
  have p := div_nonneg (spillNN r k l (by linarith : 0 ≤ T)) (Nat.cast_nonneg (α:=ℝ) n)
  have a' := abs_le.mp (cl _ _ t le)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def rho (n r g : ℕ) : ℝ := g / base n r
def coeff (n r : ℕ) (h : ℕ → ℕ) (q : ℕ) : ℝ := (h q:ℝ)*(q-1:ℕ)/(base n r)^(q-1)
def coeffMax (r k : ℕ) : ℝ := (linkCap r k:ℝ)*k

lemma rhoNN (n r g : ℕ) : 0 ≤ rho n r g := by unfold rho base;positivity
lemma coeffNN (n r : ℕ) (h : ℕ → ℕ) (q : ℕ) : 0 ≤ coeff n r h q := by unfold coeff base;positivity
lemma coeffMaxNN (r k : ℕ) : 0 ≤ coeffMax r k := by unfold coeffMax;positivity

lemma Board.Regular.rhoLe (w : H.Regular n g h) : rho n r g ≤ 2*j := by
  rw [rho,div_le_iff₀ (basePos w.pos r),base]
  exact_mod_cast w.degLim

lemma Board.Regular.coeffLe (w : H.Regular n g h) (u : q ∈ rows k) :
    coeff n r h q ≤ coeffMax r k := by
  obtain ⟨a,b⟩ := inRows.mp u
  have d := basePos w.pos r
  have g' := w.link a b
  rw [coeff,div_le_iff₀ (by positivity),coeffMax,base,← pow_mul,mul_comm (_ * (k:ℝ)),
    ← mul_assoc]
  exact_mod_cast Nat.mul_le_mul g' (show q-1 ≤ k by omega)

lemma sumDiff {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p]
    {a b : α → ℝ} {e : ℝ} (u : 0 ≤ e)
    (z : ∀ i ∈ S, p i → |a i - b i| ≤ e) :
    |(∑ i ∈ S, a i) - ∑ i ∈ S, b i| ≤ S.card*e + ∑ i ∈ S with ¬ p i, |a i - b i| := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← sum_filter_add_sum_filter_not S p]
  apply add_le_add _ le_rfl
  have y := sum_le_sum (s:=S.filter p) (fun i h =>
    z i (mem_filter.mp h).1 (mem_filter.mp h).2)
  rw [sum_const,nsmul_eq_mul] at y
  exact y.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset p S)) u)

lemma absCap {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (lx : x ≤ c) (ly : y ≤ c) :
    |x-y| ≤ c := abs_le.mpr ⟨by linarith,by linarith⟩

end
end BES.Greedy
end
