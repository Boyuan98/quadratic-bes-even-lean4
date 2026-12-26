module
public import Transversals
public import CoinPrices
public import RepeatDelete
@[expose] public section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}
variable {E L : ℕ → System} {I U J : Finset ℕ} {p a x c δ : ℝ}

lemma Transversals.bad (t : Transversals I U E L N (r+2) b)
    (h : J ∈ failures k E L I) :
    J ⊆ I ∧ J.card ≤ k ∧ J.biUnion (verts E) ⊆ U ∧
      (J.biUnion (verts E)).card ≤ r*J.card+2 ∧
      (¬(J.biUnion (verts E)).card ≤ r*J.card+1 →
        b*J.card+2 ≤ (J.biUnion (unpaid E L)).card + J.card) := by
  obtain ⟨y,z⟩ := mem_filter.mp h
  have u := mem_powerset.mp y
  have l : J.card ≤ k := by
    by_contra n
    exact z (fun _ e => (n e).elim)
  refine ⟨u,l,biUnion_subset.mpr (fun _ i => t.sub _ (u i)),?_⟩
  have s : vol (verts E) J = r*J.card + 2*J.card := by
    rw [vol,sum_congr rfl (fun i m => t.order i (u m)),sum_const,smul_eq_mul]
    ring
  have w : vol (unpaid E L) J = b*J.card := by
    rw [vol,sum_congr rfl (fun i m => t.debts i (u m)),sum_const,smul_eq_mul,mul_comm]
  constructor
  · by_contra n
    exact z (fun _ _ => ⟨by omega,fun _ _ => by omega⟩)
  intro n
  by_contra g
  exact z (fun _ _ => ⟨by omega,fun _ _ => by omega⟩)

lemma Transversals.layer (t : Transversals I U E L N (r+2) b)
    (lN : 1 ≤ N) (room : r*q+2 ≤ U.card)
    (hx : 0 < x) (lx : x ≤ 1) (hc : 0 < c) (ha : 0 ≤ a)
    (e : a*x^b = c*x) (pin : p*(N:ℝ)^r = a) (k : ℕ) :
    (∑ J ∈ failures k E L I with J.card = q, price (unpaid E L) p x J) ≤
      patternCost (r+2) (r*q+1)*a^q*N +
      patternCost (r+2) (r*q+2)*c^q*x^2*(N:ℝ)^2 := by
  let short := fun J : Finset ℕ => (J.biUnion (verts E)).card ≤ r*q+1
  rw [← sum_filter_add_sum_filter_not _ short]
  apply add_le_add
  · rw [← pow_one (N:ℝ)]
    apply priceSum (z:=1) lN pin (by positivity) t.inj t.room (by omega)
    · intro J h
      obtain ⟨y,g⟩ := mem_filter.mp h
      obtain ⟨u,_,v,_⟩ := t.bad (mem_filter.mp y).1
      exact ⟨u,v,g⟩
    intro J h
    refine ⟨(mem_filter.mp (mem_filter.mp h).1).2,?_⟩
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx.le lx)
  · rw [mul_assoc (patternCost _ _) (c^q) (x^2)]
    apply priceSum (z:=2) lN pin (by positivity) t.inj t.room room
    · intro J h
      obtain ⟨m,y⟩ := mem_filter.mp (mem_filter.mp h).1
      obtain ⟨u,_,v,w,_⟩ := t.bad m
      rw [y] at w
      exact ⟨u,v,w⟩
    intro J h
    obtain ⟨y,g⟩ := mem_filter.mp h
    obtain ⟨m,z⟩ := mem_filter.mp y
    obtain ⟨_,_,_,_,w⟩ := t.bad m
    rw [z] at w
    exact ⟨z,payPower hx lx hc e (w g)⟩

lemma Transversals.total (t : Transversals I U E L N (r+2) b)
    (lN : 1 ≤ N) (room : r*k+2 ≤ U.card)
    (hx : 0 < x) (lx : x ≤ 1) (hc : 0 < c) (ha : 0 ≤ a)
    (e : a*x^b = c*x) (pin : p*(N:ℝ)^r = a) :
    (∑ J ∈ failures k E L I, price (unpaid E L) p x J) ≤
      poolCost (r+2) r k 1 a*N + poolCost (r+2) r k 2 c*x^2*(N:ℝ)^2 := by
  have g : ∀ J ∈ failures k E L I, J.card ∈ range (k+1) :=
    fun _ m => mem_range.mpr (Nat.lt_succ_of_le (t.bad m).2.1)
  rw [← sum_fiberwise_of_maps_to g,poolCost,poolCost,sum_mul,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro q h
  have w := Nat.mul_le_mul_left r (Nat.le_of_lt_succ (mem_range.mp h))
  exact t.layer lN (by omega) hx lx hc ha e pin k

end
end BES.Construct
end
