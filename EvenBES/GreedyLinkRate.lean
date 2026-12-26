module
public import GreedySlice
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

def linkErr (r k l : ℕ) (T : ℝ) :=
  coeffMax r k*spill r k (l+k) T + rareK r k (l*(r+2))*(k*T^(l+k))
lemma linkErrNN (r k l : ℕ) (p : 0 ≤ T) : 0 ≤ linkErr r k l T :=
  add_nonneg (mul_nonneg (coeffMaxNN _ _) (spillNN _ _ _ p)) (mul_nonneg (rareKnn _ _ _) (by positivity))

lemma Board.Regular.linkRate (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (ep : 0 ≤ ε) (gu : G.Unit) (cl : Close H n μ G (l+k) ε)
    (t : H.Test X Y) (s : X.card+Y.card ≤ l) (m : x ∈ X) (y : q ∈ rows k) :
    |linkRow H n μ X Y x q - coeff n r h q * term H G X Y q| ≤
    coeffMax r k*ε + linkErr r k l T / n := by
  have d := basePos w.pos r
  have hp : 0 ≤ T := by linarith
  have sp := spillNN r k (l+k) hp
  have l' : 0 ≤ ε + spill r k (l+k) T/n := by positivity
  have a := sumDiff (H.atCrit x q) (fun C => H.Fresh (X ∪ Y) C x)
    (a:=slice H n μ X Y x) (b:=fun _ => model n r q (term H G X Y q))
    (show 0 ≤ model n r q (ε + spill r k (l+k) T/n) by unfold model;positivity)
    (fun _ o z => w.cleanSlice cap tp cl t s m o z)
  have identity : ∀ z, ((H.atCrit x q).card:ℝ) * model n r q z = coeff n r h q * z := by
    intro z
    rw [w.links x q,model,coeff]
    ring
  have eq : (∑ C ∈ H.atCrit x q, slice H n μ X Y x C) = linkRow H n μ X Y x q := by
    simp only [slice,linkRow,sumQuot]
  rw [eq,sum_const,nsmul_eq_mul,identity,identity] at a
  apply a.trans
  have hw := (vUpper H (X ∪ Y)).trans (Nat.mul_le_mul_right _ ((card_union_le _ _).trans s))
  have g' := mul_le_mul_of_nonneg_right (w.coeffLe y) l'
  refine le_trans (add_le_add g' (w.rare hw (show 0 ≤ k*T^(l+k) by positivity)
    (fun C => leftCount C Y x) _ ?_)) ?_
  swap
  · unfold linkErr
    exact le_of_eq (by ring)
  intro C u
  obtain ⟨a,b⟩ := mem_filter.mp u
  obtain ⟨c,v,e⟩ := atCritMem.mp a
  have o := (t.left m c v).2
  have f := c.high
  exact ⟨by omega,dirtyOutside t m c v b,w.dirtySlice cap tp gu t s m a⟩

end
end BES.Greedy
end
