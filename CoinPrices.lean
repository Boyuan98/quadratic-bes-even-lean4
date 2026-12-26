module
public import ThinCount
public import CoinPick
@[expose] public section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

def poolCost (s r k z : ℕ) (a : ℝ) :=
  ∑ q ∈ range (k+1), patternCost s (r*q+z) * a^q

lemma poolNonneg (s r k z : ℕ) {a : ℝ} (l : 0 ≤ a) :
    0 ≤ poolCost s r k z a :=
  sum_nonneg (fun _ _ => by unfold patternCost; positivity)

variable {p a x c : ℝ}

lemma payPower (hx : 0 < x) (lx : x ≤ 1) (hc : 0 < c) (e : a*x^b = c*x)
    (le : b*q+2 ≤ m+q) : a^q*x^m ≤ c^q*x^2 := by
  apply le_of_mul_le_mul_right _ (show 0 < (x^b)^q by positivity)
  have l := pow_le_pow_of_le_one hx.le lx le
  calc
    _ = (a*x^b)^q*x^m := by rw [mul_pow]; ring
    _ = c^q*x^(m+q) := by rw [e,mul_pow,pow_add];ring
    _ ≤ c^q*x^(b*q+2) := mul_le_mul_of_nonneg_left l (by positivity)
    _ = _ := by rw [pow_add,pow_mul]; ring

variable {α γ : Type} [DecidableEq α] [DecidableEq γ] {I : Finset α}
  {X : α → Finset γ} {U : Finset γ} {D : Finset (Finset α)}
  {B : α → System}

def price (B : α → System) (p x : ℝ) (J : Finset α) := p^J.card * x^(J.biUnion B).card

lemma priceSum {z : ℕ} {v : ℝ} (lN : 1 ≤ N)
    (pin : p*(N:ℝ)^r = a) (vn : 0 ≤ v)
    (inj : Set.InjOn X I) (u : U.card = s*N) (l : r*q+z ≤ U.card)
    (small : ∀ J ∈ D, J ⊆ I ∧ J.biUnion X ⊆ U ∧ (J.biUnion X).card ≤ r*q+z)
    (cost : ∀ J ∈ D, J.card = q ∧ a^q*x^(J.biUnion B).card ≤ v) :
    (∑ J ∈ D, price B p x J) ≤ patternCost s (r*q+z) * v * (N:ℝ)^z := by
  have nn : (0:ℝ) < N := by exact_mod_cast lN
  have h := simpleCount inj u l small
  · apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)^(r*q) by positivity)
    rw [sum_mul]
    have e : ∀ J ∈ D, price B p x J * (N:ℝ)^(r*q) ≤ v := by
      intro T t
      obtain ⟨f,g⟩ := cost T t
      unfold price
      rw [f,pow_mul,mul_right_comm,← mul_pow,pin]
      exact g
    have z' := sum_le_sum e
    rw [sum_const,nsmul_eq_mul] at z'
    apply z'.trans
    apply (mul_le_mul_of_nonneg_right h vn).trans
    rw [pow_add]
    exact le_of_eq (by ring)

end
end BES.Construct
end
