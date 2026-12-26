module
public import GreedyAim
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

def pairErr (r k j l : ℕ) (T : ℝ) :=
  2*(j:ℝ)*spill r k (l+k) T + (box r (l*(r+2)+r):ℝ)*T^l

lemma pairErrNN (r k j l : ℕ) (p : 0 ≤ T) : 0 ≤ pairErr r k j l T :=
  add_nonneg (mul_nonneg (by positivity) (spillNN _ _ _ p)) (by positivity)

lemma badPair (y : p ∈ H.paid X) (m : f ∈ H.atPair p)
    (z : ¬ H.pt f ∩ H.v (X ∪ Y) = p) : (H.pt f \ H.v (X ∪ Y)).card < r := by
  obtain ⟨u,c⟩ := pairInfo y
  have s := subset_inter (mem_powersetCard.mp (H.inside _ (atPairMem.mp m))).1
    (u.trans (vMono (subset_union_left (s₂:=Y))))
  have e := card_lt_card (show p ⊂ H.pt f ∩ H.v (X ∪ Y) from
    ⟨s,fun w => z (Subset.antisymm w s)⟩)
  have a := card_sdiff_add_card_inter (H.pt f) (H.v (X ∪ Y))
  rw [H.ar] at a
  omega

lemma Board.Regular.pairRate (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (ep : 0 ≤ ε) (gu : G.Unit) (cl : Close H n μ G (l+k) ε)
    (t : H.Test X Y) (s : X.card+Y.card ≤ l) (y : p ∈ H.paid X) :
    |pairRow H n μ X Y p - rho n r g * G.val (X.card+1) Y.card ((H.paid X).card+(j-1))| ≤
    (2*j:ℝ)*ε + pairErr r k j l T / n := by
  let a := fun f => fee H n μ X Y f (.pair p)
  let b := G.val (X.card+1) Y.card ((H.paid X).card+(j-1))
  let good := fun f => H.pt f ∩ H.v (X ∪ Y) = p
  have hp : 0 ≤ T := by linarith
  have d := basePos w.pos r
  have np : 0 < (n:ℝ) := by exact_mod_cast w.pos
  have sp := spillNN r k (l+k) hp
  have z : ∀ f ∈ H.atPair p, good f → |a f - b| ≤ ε + spill r k (l+k) T/n := by
    intro f m e
    have r' := atPairMem.mp m
    obtain ⟨t',o,u⟩ := t.addPay y r' e
    have xx := card_insert_of_notMem (show f ∉ X from fun v => o (mem_union_left _ v))
    have jp := H.jp
    have kk := w.kk
    have q := (paidUnique (Y:=Y) y r' e).approx w cap tp cl (by rw [union_empty];exact t')
      (by rw [union_empty,xx];omega)
    rw [card_empty,pow_zero,mul_one,union_empty,xx,show (H.paid (insert f X)).card =
      (H.paid X).card+(j-1) by omega] at q
    exact q
  have eq := w.degree p (w.paid _ y)
  have u := sumDiff (H.atPair p) good (a:=a) (b:=fun _ => b)
    (show 0 ≤ ε + spill r k (l+k) T/n by positivity) z
  rw [sum_const,nsmul_eq_mul,eq] at u
  let F := (H.atPair p).filter (fun i => ¬ good i)
  have e : ∀ i ∈ F, |a i - b| ≤ T^l := by
    intro i _
    exact absCap (feeNN _ _ _ _ _ _ _) (gu.nn _ _ _)
      ((feeLe _ _ _ _ _ _ _).trans ((cap.le _ _).trans (pow_le_pow_right₀ tp (by omega))))
      ((gu.le _ _ _).trans (one_le_pow₀ tp))
  have v := sum_le_sum e
  rw [sum_const,nsmul_eq_mul] at v
  have hw := (vUpper H (X ∪ Y)).trans (Nat.mul_le_mul_right _ ((card_union_le _ _).trans s))
  have r' := w.singleRare (S:=F) hw
    (fun _ m => badPair y (mem_filter.mp m).1 (mem_filter.mp m).2)
  have us : (F.card:ℝ)*T^l / base n r ≤ (box r (l*(r+2)+r):ℝ)*T^l/n := by
    rw [div_le_div_iff₀ d np]
    linarith only [mul_le_mul_of_nonneg_right r' (pow_nonneg hp l)]
  change |(∑ f ∈ H.atPair p, a f) / base n r - rho n r g * b| ≤ _
  rw [rho,div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos d]
  apply (div_le_div_of_nonneg_right (u.trans (add_le_add le_rfl v)) d.le).trans
  rw [add_div,mul_div_right_comm]
  have z' := mul_le_mul_of_nonneg_right w.rhoLe (show 0 ≤ ε + spill r k (l+k) T/n by positivity)
  apply (add_le_add z' us).trans
  unfold pairErr
  exact le_of_eq (by ring)

end
end BES.Greedy
end
