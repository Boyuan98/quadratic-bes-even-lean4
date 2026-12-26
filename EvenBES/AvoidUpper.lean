module
public import PruneStep
public import Assembly
@[expose] public section
namespace BES.Construct
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B E : Fam α} {X : Finset α} {i j k n m : ℕ}

lemma baseline (k : ℕ) : 1/6 ≤ answer k := by
  have u := gain (D k)
  have h := Nat.cast_nonneg (α:=ℝ) (D k)
  have p : 0 < 1/(36*(D k:ℝ)+12) := by positivity
  unfold answer
  split_ifs <;> linarith

lemma pcount (G : Fam α) (j : ℕ) : (pairs G j).card ≤ (V G).card.choose 2 := by
  have s : pairs G j ⊆ (V G).powersetCard 2 := filter_subset _ _
  exact (card_le_card s).trans (card_powersetCard _ _).le

lemma maxAdmissible (hk : 8 ≤ k) (ev : Even k) (a : Adm k G) :
    (G.card:ℝ) ≤ answer k * (V G).card^2 := by
  have b : 2*((V G).card.choose 2 : ℝ) ≤ ((V G).card:ℝ)^2 := by
    have z : 2*(V G).card.choose 2 ≤ (V G).card^2 := by
      rw [Nat.choose_two_right,pow_two]
      have u := Nat.mul_le_mul_left (V G).card (Nat.sub_le (V G).card 1)
      omega
    exact_mod_cast z
  by_cases nd : ¬ 3 ∣ k
  · have y : 8*G.card ≤ 3*(V G).card.choose 2 := by
      have := theorem51 a hk ev
      have := pcount G (k/2)
      omega
    have u : 8*(G.card:ℝ) ≤ 3*((V G).card.choose 2 : ℝ) := by exact_mod_cast y
    rw [show answer k = 3/16 by simp [answer,nd]]
    linarith
  by_cases x : k % 12 = 6
  · have y : 11*G.card ≤ 4*(V G).card.choose 2 := by
      obtain ⟨m,rfl⟩ : 6 ∣ k := by omega
      exact Six.theorem62 a (by omega)
    have u : 11*(G.card:ℝ) ≤ 4*((V G).card.choose 2 : ℝ) := by exact_mod_cast y
    rw [show answer k = 2/11 by simp [answer,nd,x]]
    linarith
  by_cases z : k = 12
  · subst k
    have u : 92*(G.card:ℝ) ≤ 31*((V G).card.choose 2 : ℝ) := by exact_mod_cast Eight.theorem81 a
    have eq : D 12 = 15 := by decide +kernel
    rw [show answer 12 = 31/184 by norm_num [answer,eq]]
    linarith
  obtain ⟨j,e⟩ := ev
  obtain ⟨m,rfl⟩ : 12 ∣ k := by omega
  have l : 2 ≤ m := by omega
  obtain ⟨p,q⟩ := Ten.Model.coeffBounds m
  have y := Nine.finite94 l p q (Ten.light l) a
  have u : ((pairs G (12*m)).card:ℝ) ≤ ((V G).card.choose 2 : ℝ) := by
    exact_mod_cast pcount G (12*m)
  have eq : answer (12*m) = 1/(2*Ten.Model.coeff m) := by
    simp only [answer,ite_eq_right nd,ite_eq_right x]
    have nn := Nat.cast_nonneg (α:=ℝ) (D (12*m))
    rw [div_eq_div_iff (by linarith) (by linarith)]
    unfold Ten.Model.coeff
    have h : 2*(D (12*m):ℝ)+1 ≠ 0 := by linarith
    field_simp
    ring
  rw [eq,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < 2*Ten.Model.coeff m)]
  linarith

lemma stepCost {v w : ℕ} {c : ℝ} (p : 1/6 ≤ c) (h : w+3 ≤ v) :
    (w:ℝ)+0 ≤ v ∧ c*(w:ℝ)^2 + (v:ℝ)-3 ≤ c*(v:ℝ)^2 := by
  have l : (w:ℝ)+3 ≤ v := by exact_mod_cast h
  have wn := Nat.cast_nonneg (α:=ℝ) w
  have sub : (w:ℝ)^2 ≤ ((v:ℝ)-3)^2 := by nlinarith
  have t := mul_le_mul_of_nonneg_left sub (show 0 ≤ c by linarith)
  have r := mul_le_mul_of_nonneg_right p (show 0 ≤ 6*(v:ℝ)-9 by linarith)
  constructor <;> linarith

theorem pruneBound {c : ℝ} (p : 1/6 ≤ c)
    (upperAdm : ∀ H : Fam α, Adm k H → (H.card:ℝ) ≤ c*(V H).card^2) (a : Avoid k G) :
    (G.card:ℝ) ≤ c * (V G).card^2 + (k:ℝ)*(V G).card := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases g : Adm k G
    · exact (upperAdm _ g).trans (le_add_of_nonneg_right (by positivity))
    obtain ⟨B,s,h,y⟩ := pruneStep a g
    have w := ih B s ⟨fun _ m => a.1 _ (s.1 m),fun _ m => a.2 _ (m.trans s.1)⟩
    have r : (G.card:ℝ)+3 ≤ B.card + (k:ℝ) + (V G).card := by
      exact_mod_cast (show G.card+3 ≤ B.card+k+(V G).card by omega)
    have l : ((V B).card:ℝ)+3 ≤ (V G).card := by exact_mod_cast h
    have cost := (stepCost p h).2
    have q := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) k)
    linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem finiteAvoid (hk : 8 ≤ k) (ev : Even k) (a : Avoid k G) :
    (G.card:ℝ) ≤ answer k * (V G).card^2 + (k:ℝ)*(V G).card :=
  pruneBound (baseline k) (fun _ => maxAdmissible hk ev) a

end
end BES.Construct
end
