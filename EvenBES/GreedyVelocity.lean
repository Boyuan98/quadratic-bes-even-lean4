module
public import GreedyLinkRate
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

def up (G : Aim) (j x y u : ℕ) :=
  (y:ℝ)*G.val (x+1) (y-1) (u+j)

def slope (n r k j g : ℕ) (h : ℕ → ℕ) (G : Aim) (x y u : ℕ) :=
  up G j x y u - (u*(rho n r g * G.val (x+1) y (u+(j-1))) +
    x*(∑ q ∈ rows k, coeff n r h q * G.val (x+1) (y+(q-2)) (u+j)))

def amp (r k j : ℕ) : ℝ :=
  1+(j:ℝ)*(2*j)+(rows k).card*coeffMax r k
def bias (r k j l : ℕ) (T : ℝ) :=
  (l:ℝ)*spill r k l T + l*j*pairErr r k j l T + l*(rows k).card*linkErr r k l T

lemma ampNN (r k j : ℕ) : 0 ≤ amp r k j := by
  have := coeffMaxNN r k
  unfold amp
  positivity

lemma biasNN (r k j l : ℕ) (a : 0 ≤ T) : 0 ≤ bias r k j l T := by
  have := spillNN r k l a
  have := pairErrNN r k j l a
  have := linkErrNN r k l a
  unfold bias
  positivity

lemma sumDelta {α : Type} {C : Finset α} {u v : α → ℝ} {e : ℝ}
    (d : ∀ i ∈ C, |u i - v i| ≤ e) :
    |(∑ i ∈ C, u i) - ∑ i ∈ C, v i| ≤ C.card*e := by
  have y := sum_le_sum d
  rw [sum_const,nsmul_eq_mul] at y
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans y

lemma sumDelta' {α : Type} {C : Finset α} {u : α → ℝ} {b e L : ℝ}
    (d : ∀ i ∈ C, |u i - b| ≤ e) (l : (C.card:ℝ) ≤ L) (p : 0 ≤ e) :
    |(∑ i ∈ C, u i) - C.card*b| ≤ L*e := by
  have y := sumDelta (v:=fun _ => b) d
  rw [sum_const,nsmul_eq_mul] at y
  exact y.trans (mul_le_mul_of_nonneg_right l p)

lemma addDelta {x y u v a b : ℝ} (p : |x-u| ≤ a) (q : |y-v| ≤ b) :
    |x+y-(u+v)| ≤ a+b := by
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add p q)

lemma subDelta {x y u v a b : ℝ} (p : |x-u| ≤ a) (q : |y-v| ≤ b) :
    |x-y-(u-v)| ≤ a+b := by
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add p q)

lemma Board.Regular.velocity (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (ep : 0 ≤ ε) (gu : G.Unit) (cl : Close H n μ G (l+k) ε)
    (t : H.Test X Y) (s : X.card+Y.card ≤ l) :
    |gain H n μ X Y - drain H n μ X Y -
      slope n r k j g h G X.card Y.card (H.paid X).card| ≤
      l*amp r k j*ε + bias r k j l T/n := by
  have hp : 0 ≤ T := by linarith
  have sp := spillNN r k l hp
  have pp := pairErrNN r k j l hp
  have lp := linkErrNN r k l hp
  have cp := coeffMaxNN r k
  have u : |gain H n μ X Y - up G j X.card Y.card (H.paid X).card| ≤
      l*(ε+spill r k l T/n) := by
    apply sumDelta' _ (by exact_mod_cast (show Y.card ≤ l by omega)) (by positivity)
    intro f m
    have z := t.move m
    have nf : f ∉ X := disjoint_right.mp t.dis m
    have d : Disjoint (H.pay f) (H.paid X) := by
      apply disjoint_left.mpr
      intro p a b
      obtain ⟨i,v,q⟩ := mem_biUnion.mp b
      exact disjoint_left.mp (t.free _ v).1 q (paidMem m a)
    have := w.kk
    have y := cl _ _ z (by rw [card_insert_of_notMem nf,card_erase_of_mem m];omega)
    rw [card_insert_of_notMem nf,card_erase_of_mem m,paidIns,card_union_of_disjoint d,
      H.charge,add_comm j] at y
    have e := w.moveCost cap tp t (show X.card ≤ l by omega) (show Y.card ≤ l by omega) m
    have e' := lossNN n μ H X (Y.erase f) f
    have p := abs_le.mp y
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have mv := (paidUpper H X).trans (Nat.mul_le_mul_right j (show X.card ≤ l by omega))
  have v := sumDelta' (u:=pairRow H n μ X Y)
    (fun p y => w.pairRate cap tp ep gu cl t s y)
    (show ((H.paid X).card:ℝ) ≤ (l:ℝ)*j by exact_mod_cast mv) (by positivity)
  have z := sumDelta' (C:=X) (u:=fun x => ∑ q ∈ rows k, linkRow H n μ X Y x q)
    (fun x m => sumDelta (C:=rows k) (u:=linkRow H n μ X Y x)
      (v:=fun q => coeff n r h q * term H G X Y q)
      (fun q y => w.linkRate cap tp ep gu cl t s m y))
    (show (X.card:ℝ) ≤ l by exact_mod_cast (show X.card ≤ l by omega)) (by positivity)
  rw [bills]
  apply (subDelta u (addDelta v z)).trans
  unfold amp bias
  exact le_of_eq (by ring)

end
end BES.Greedy
end
