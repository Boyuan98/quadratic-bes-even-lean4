module
public import PackAll
@[expose] public section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

open Filter Topology

open Block

def limitValue (k : ℕ) : ℝ := limsup (admDensity k) atTop

lemma admNil {α : Type} [DecidableEq α] (k : ℕ) : Adm k (∅ : Fam α) := by
  refine ⟨by simp [Triple],fun S s n => ?_⟩
  obtain ⟨e,h⟩ := n
  exact (notMem_empty _ (s h)).elim

lemma twiceChoose (n : ℕ) : 2*n.choose 2 ≤ n^2 := by
  rw [Nat.choose_two_right,pow_two]
  have u := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  omega

lemma admBounded (hk : 2 ≤ k) : IsBoundedUnder (· ≤ ·) atTop (admDensity k) := by
  refine ⟨1,?_⟩
  change ∀ᶠ n in atTop, admDensity k n ≤ 1
  filter_upwards [eventually_ge_atTop 1] with n h
  obtain ⟨H,a,e,_⟩ := attains (admNil (α:=Fin n) k)
  have y : H.card ≤ n^2 := by
    rcases H.eq_empty_or_nonempty with rfl|t
    · simp
    have l : near H ⊆ (V H).powersetCard 2 := filter_subset _ _
    have q := card_le_card l
    rw [card_powersetCard] at q
    have u := card_le_card (subset_univ (V H))
    rw [card_univ,Fintype.card_fin] at u
    have x := q.trans (Nat.choose_le_choose 2 u)
    have m := GlobalCount.finite a hk t
    have r := twiceChoose n
    omega
  have np : 0 < (n:ℝ) := by exact_mod_cast h
  rw [admDensity,← e,div_le_iff₀ (pow_pos np 2),one_mul]
  exact_mod_cast y

theorem packing (hk : 2 ≤ k) : Packing k := by
  intro F a z
  apply le_limsup_of_le (admBounded hk)
  intro c u
  by_contra! b
  obtain ⟨n,l,v⟩ := (u.and (packAdmissible hk a z c b)).exists
  exact v.not_ge l

lemma singleTriple (hk : 2 ≤ k) : Adm k ({{0,1,2}} : System) := by
  have t : ({0,1,2} : Finset ℕ).card = 3 := by decide
  refine ⟨by simp [Triple],fun S s n _ => ?_⟩
  obtain ⟨e,h⟩ := n
  have y := mem_singleton.mp (s h)
  subst e
  rw [Subset.antisymm s (singleton_subset_iff.mpr h),singleV,t,card_singleton]
  omega

lemma limitFloor (hk : 2 ≤ k) : 1/6 ≤ limitValue k := by
  let G : System := {{0,1,2}}
  have u := packing hk G (singleTriple hk) (singleton_nonempty _)
  have q := pcount G (k/2)
  have c : (V G).card = 3 := by rw [show G = {{0,1,2}} from rfl,singleV];decide
  rw [c,show Nat.choose 3 2 = 3 by decide] at q
  have p := nonemptyPairs hk (singleTriple hk) (singleton_nonempty _)
  have pp : 0 < ((pairs G (k/2)).card:ℝ) := by exact_mod_cast p
  have l : ((pairs G (k/2)).card:ℝ) ≤ 3 := by exact_mod_cast q
  apply le_trans _ u
  rw [show G.card = 1 from card_singleton _,Nat.cast_one,le_div_iff₀ (by positivity)]
  linarith

end
end BES.Construct
end
