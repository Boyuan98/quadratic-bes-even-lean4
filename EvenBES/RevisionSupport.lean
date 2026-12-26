module
public import BadRates
@[expose] public section

/-! For q maps with support in a t-set there are at most 2^(t*q)
    families. We count only families of size q throughout. -/
namespace BES.Revision.Sampling
open Finset Construct Seeds
open scoped Classical
noncomputable section
variable {k r q b s N : ℕ} {E L : ℕ → System} {I U : Finset ℕ}
    {p a x c : ℝ}

def record (s t q : ℕ) : ℝ := (s:ℝ)^t * (2:ℝ)^(t*q)

def budget (s r k z : ℕ) (a : ℝ) :=
  ∑ q ∈ range (k+1), record s (r*q+z) q * a^q

lemma budgetNonneg (s r k z : ℕ) {a : ℝ} (l : 0 ≤ a) : 0 ≤ budget s r k z a :=
  sum_nonneg (fun _ _ => by unfold record; positivity)

section
variable {α γ : Type} [DecidableEq α] [DecidableEq γ] {I : Finset α}
  {X : α → Finset γ} {U : Finset γ} {D : Finset (Finset α)} {B : α → System}

lemma supportCount (inj : Set.InjOn X I) (u : U.card = s*N) (l : r ≤ U.card)
    (small : ∀ J ∈ D, J ⊆ I ∧ J.biUnion X ⊆ U ∧ (J.biUnion X).card ≤ r)
    (size : ∀ J ∈ D, J.card = q) :
    (D.card:ℝ) ≤ record s r q * (N:ℝ)^r := by
  have cover : D ⊆ (U.powersetCard r).biUnion (fun t => (choices I X t).powersetCard q) := by
    intro J h
    obtain ⟨v,sub,z⟩ := small J h
    obtain ⟨t,w,y,e⟩ := exists_subsuperset_card_eq sub z l
    exact mem_biUnion.mpr ⟨t,mem_powersetCard.mpr ⟨y,e⟩,mem_powersetCard.mpr
      ⟨fun i m => mem_filter.mpr ⟨v m,biUnion_subset.mp w i m⟩, size J h⟩⟩
  have localBound : ∀ t ∈ U.powersetCard r, ((choices I X t).powersetCard q).card ≤ 2^(r*q) := by
    intro t h
    obtain ⟨_,e⟩ := mem_powersetCard.mp h
    rw [card_powersetCard,pow_mul,← e]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (countUnder inj t) q)
  have h := coverCounting cover localBound
  rw [card_powersetCard] at h
  have y := h.trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))
  rw [u,mul_pow,mul_right_comm] at y
  unfold record
  exact_mod_cast y

lemma costOn {z : ℕ} {v : ℝ} (lN : 1 ≤ N)
    (pin : p*(N:ℝ)^r = a) (vn : 0 ≤ v)
    (inj : Set.InjOn X I) (u : U.card = s*N) (l : r*q+z ≤ U.card)
    (small : ∀ J ∈ D, J ⊆ I ∧ J.biUnion X ⊆ U ∧ (J.biUnion X).card ≤ r*q+z)
    (cost : ∀ J ∈ D, J.card = q ∧ a^q*x^(J.biUnion B).card ≤ v) :
    (∑ J ∈ D, price B p x J) ≤ record s (r*q+z) q * v * (N:ℝ)^z := by
  have nn : (0:ℝ) < N := by exact_mod_cast lN
  have h := supportCount inj u l small (fun J m => (cost J m).1)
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

lemma bySize (t : Transversals I U E L N (r+2) b)
    (lN : 1 ≤ N) (room : r*q+2 ≤ U.card)
    (hx : 0 < x) (lx : x ≤ 1) (hc : 0 < c) (ha : 0 ≤ a)
    (e : a*x^b = c*x) (pin : p*(N:ℝ)^r = a) (k : ℕ) :
    (∑ J ∈ failures k E L I with J.card = q, price (unpaid E L) p x J) ≤
      record (r+2) (r*q+1) q*a^q*N +
      record (r+2) (r*q+2) q*c^q*x^2*(N:ℝ)^2 := by
  let short := fun J : Finset ℕ => (J.biUnion (verts E)).card ≤ r*q+1
  rw [← sum_filter_add_sum_filter_not _ short]
  apply add_le_add
  · rw [← pow_one (N:ℝ)]
    apply costOn (z:=1) lN pin (by positivity) t.inj t.room (by omega)
    · intro J h
      obtain ⟨y,g⟩ := mem_filter.mp h
      obtain ⟨u,_,v,_⟩ := t.bad (mem_filter.mp y).1
      exact ⟨u,v,g⟩
    intro J h
    refine ⟨(mem_filter.mp (mem_filter.mp h).1).2,?_⟩
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx.le lx)
  · rw [mul_assoc (record _ _ _) (c^q) (x^2)]
    apply costOn (z:=2) lN pin (by positivity) t.inj t.room room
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

lemma allSizes (t : Transversals I U E L N (r+2) b)
    (lN : 1 ≤ N) (room : r*k+2 ≤ U.card)
    (hx : 0 < x) (lx : x ≤ 1) (hc : 0 < c) (ha : 0 ≤ a)
    (e : a*x^b = c*x) (pin : p*(N:ℝ)^r = a) :
    (∑ J ∈ failures k E L I, price (unpaid E L) p x J) ≤
      budget (r+2) r k 1 a*N + budget (r+2) r k 2 c*x^2*(N:ℝ)^2 := by
  have g : ∀ J ∈ failures k E L I, J.card ∈ range (k+1) :=
    fun _ m => mem_range.mpr (Nat.lt_succ_of_le (t.bad m).2.1)
  rw [← sum_fiberwise_of_maps_to g,budget,budget,sum_mul,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro q h
  have w := Nat.mul_le_mul_left r (Nat.le_of_lt_succ (mem_range.mp h))
  exact bySize t lN (by omega) hx lx hc ha e pin k

end
end BES.Revision.Sampling
end
