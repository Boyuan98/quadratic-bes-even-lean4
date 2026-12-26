module
public import Warp
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

variable {α γ : Type} [DecidableEq α] [DecidableEq γ] {I : Finset α}
  {X : α → Finset γ} {U : Finset γ} {D : Finset (Finset α)}

lemma coverCounting {ι : Type} [DecidableEq ι] {Y : Finset ι} {W : ι → Finset α}
    (c : I ⊆ Y.biUnion W) (bound : ∀ y ∈ Y, (W y).card ≤ r) : I.card ≤ Y.card * r := by
  have w := sum_le_sum bound
  rw [sum_const,smul_eq_mul] at w
  exact (card_le_card c).trans (card_biUnion_le.trans w)

def choices (I : Finset α) (X : α → Finset γ) (t : Finset γ) :=
  I.filter (fun a => X a ⊆ t)

omit [DecidableEq α] in
lemma countUnder (inj : Set.InjOn X I) (t : Finset γ) :
    (choices I X t).card ≤ 2^t.card := by
  have sub : (choices I X t).image X ⊆ t.powerset := image_subset_iff.mpr
    (fun _ m => mem_powerset.mpr (mem_filter.mp m).2)
  have y := card_le_card sub
  rwa [card_image_of_injOn (inj.mono (show choices I X t ⊆ I from filter_subset _ _)),card_powerset] at y

lemma countSmall (l : r ≤ U.card)
    (small : ∀ J ∈ D, J ⊆ I ∧ J.biUnion X ⊆ U ∧ (J.biUnion X).card ≤ r)
    (bound : ∀ t ⊆ U, t.card = r → (choices I X t).card ≤ m) :
    D.card ≤ U.card^r * 2^m := by
  have c : D ⊆ (U.powersetCard r).biUnion (fun t => (choices I X t).powerset) := by
    intro J h
    obtain ⟨s,sub,z⟩ := small J h
    obtain ⟨t,u,v,e⟩ := exists_subsuperset_card_eq sub z l
    exact mem_biUnion.mpr ⟨t,mem_powersetCard.mpr ⟨v,e⟩,
      mem_powerset.mpr (fun i y => mem_filter.mpr ⟨s y,biUnion_subset.mp u i y⟩)⟩
  have b : ∀ t ∈ U.powersetCard r, (choices I X t).powerset.card ≤ 2^m := by
    intro t h
    obtain ⟨u,e⟩ := mem_powersetCard.mp h
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (bound t u e)
  apply (coverCounting c b).trans
  rw [card_powersetCard]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

def patternCost (s r : ℕ) : ℝ := (s:ℝ)^r * ((2:ℝ)^(2^r : ℕ))

lemma simpleCount (inj : Set.InjOn X I) (u : U.card = s*N) (l : r ≤ U.card)
    (small : ∀ J ∈ D, J ⊆ I ∧ J.biUnion X ⊆ U ∧ (J.biUnion X).card ≤ r) :
    (D.card:ℝ) ≤ patternCost s r * (N:ℝ)^r := by
  have y := countSmall (m:=2^r) l small (fun t _ e => by rw [← e]; exact countUnder inj t)
  rw [u,mul_pow,mul_right_comm] at y
  unfold patternCost
  exact_mod_cast y

end
end BES.Construct
end
