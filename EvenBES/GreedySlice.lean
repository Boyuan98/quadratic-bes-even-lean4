module
public import GreedyPairRate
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
variable {G : Aim} {ε : ℝ}
lemma absTimes {a b : ℝ} (h : 0 ≤ b) : |a*b| = |a| * b := by rw [abs_mul,abs_of_nonneg h]

def slice (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι))
    (X Y : Finset ι) (x : ι) (C : Finset ι) :=
  (∑ f ∈ C.erase x, fee H n μ X Y f (.link x C)) / base n r
def model (n r q : ℕ) (b : ℝ) := (↑(q-1) : ℝ)*b/(base n r)^(q-1)

def term (H : Board ι r k j) (G : Aim) (X Y : Finset ι) (q : ℕ) :=
  G.val (X.card+1) (Y.card+(q-2)) ((H.paid X).card+j)

lemma Board.Regular.cleanSlice (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (cl : Close H n μ G (l+k) ε) (t : H.Test X Y) (s : X.card+Y.card ≤ l)
    (m : x ∈ X) (o : C ∈ H.atCrit x q) (a : H.Fresh (X ∪ Y) C x) :
    |slice H n μ X Y x C - model n r q (term H G X Y q)| ≤
      model n r q (ε + spill r k (l+k) T/n) := by
  obtain ⟨c,v,e⟩ := atCritMem.mp o
  have low := c.low
  have high := c.high
  have d := basePos w.pos r
  have each : ∀ f ∈ C.erase x, |fee H n μ X Y f (.link x C) * (base n r)^(q-2)
      - term H G X Y q| ≤ ε + spill r k (l+k) T/n := by
    intro f u
    obtain ⟨sx,sy,sc,_⟩ := a.stats c v u
    have y := (linkUnique t c m v u a).approx w cap tp cl (a.test c m v u t)
      (by rw [sx,sy];omega)
    have er := restSize v u
    rw [sx,sy,sc,e,show (rest C x f).card = q-2 by omega] at y
    exact y
  have b := (abs_sum_le_sum_abs _ _).trans (sum_le_sum each)
  rw [sum_sub_distrib,← sum_mul,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_erase_of_mem v,e] at b
  rw [slice,model,model,le_div_iff₀ (by positivity)]
  rw [← absTimes (by positivity : 0 ≤ (base n r)^(q-1))]
  -- clear the common denominator
  rw [sub_mul,div_mul_cancel₀ _ (by positivity)]
  have z : (base n r)^(q-1) = base n r * (base n r)^(q-2) := by
    rw [← pow_succ',show q-2+1=q-1 by omega]
  rw [z,← mul_assoc,div_mul_cancel₀ _ d.ne']
  exact b

lemma Board.Regular.dirtySlice (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (gu : G.Unit) (t : H.Test X Y) (s : X.card+Y.card ≤ l)
    (m : x ∈ X) (o : C ∈ H.atCrit x q) :
    |slice H n μ X Y x C - model n r q (term H G X Y q)| * (base n r)^(leftCount C Y x)
    ≤ k*T^(l+k) := by
  obtain ⟨c,v,e⟩ := atCritMem.mp o
  have d := basePos w.pos r
  have high := c.high
  have hp : 0 ≤ T := by linarith
  have b : (q-1:ℕ) ≤ k := by omega
  have qk : ((q-1:ℕ):ℝ) ≤ k := by exact_mod_cast b
  have dp : 1 ≤ base n r := one_le_pow₀ (by exact_mod_cast w.pos)
  rw [← absTimes (by positivity : 0 ≤ (base n r)^(leftCount C Y x)),sub_mul,slice,model]
  have p := gu.nn (X.card+1) (Y.card+(q-2)) ((H.paid X).card+j)
  have z : 0 ≤ term H G X Y q := p
  have u : 0 ≤ ∑ f ∈ C.erase x, fee H n μ X Y f (.link x C) :=
    sum_nonneg (fun _ _ => feeNN _ _ _ _ _ _ _)
  refine absCap (by positivity) (by positivity) ?_ ?_
  · rw [div_mul_eq_mul_div,div_le_iff₀ d,sum_mul]
    apply (sum_le_sum (s:=C.erase x) (fun f y =>
      feeBound (X:=X) w cap tp (show Y.card ≤ l by omega) c v y)).trans
    rw [sum_const,card_erase_of_mem v,e,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right qk (by positivity)
  have z' := (t.left m c v).2
  rw [e] at z'
  have tm : term H G X Y q ≤ 1 := gu.le _ _ _
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply mul_le_mul _ (pow_le_pow_right₀ dp z') (by positivity) (by positivity)
  exact mul_le_mul qk (tm.trans (one_le_pow₀ tp)) z (Nat.cast_nonneg _)

end
end BES.Greedy
end
