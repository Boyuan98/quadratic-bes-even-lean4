import Paper
open BES Filter Topology Finset
variable {α : Type} [DecidableEq α] {G : Fam α}

theorem check71 (a : Adm 12 G)
    (b : ∀ S ⊆ G, Tight S → S.card ≠ 4 ∧ S.card ≠ 6)
    {w : Fam α → Finset α → ℝ} (h : Seven.FairReal G w) :
    (∀ p, 0 ≤ Seven.realScore G w p ∧ Seven.realScore G w p ≤ 31) ∧
    (∀ p, Seven.realScore G w p ≠ 0 → Witness G p 1 ∨ Witness G p 2 ∨ Witness G p 3 ∨ Witness G p 5) ∧
    92*(G.card:ℝ) ≤ ∑ p ∈ (V G).powersetCard 2, Seven.realScore G w p :=
  Seven.real71 ⟨a,b⟩ h

theorem check81 (a : Adm 12 G) :
    92*G.card ≤ 31*(V G).card.choose 2 := Eight.theorem81 a

theorem checkWeights (a : Adm 12 G) :
    ∃ w : Finset α → ℝ, (∀ p, 0 ≤ w p ∧ w p ≤ 1) ∧
      (∀ p, w p ≠ 0 → p ∈ pairs G 6) ∧
      (∀ p, ¬ Witness G p 1 → ¬ Witness G p 2 → ¬ Witness G p 3 → ¬ Witness G p 4 →
        ¬ Witness G p 6 → w p ≤ 2/31) ∧
      92*(G.card:ℝ)/31 ≤ ∑ p ∈ (V G).powersetCard 2, w p :=
  Eight.precise81 a

theorem checkTwelve : Assembly.TwelveUpper := Assembly.twelve
theorem checkLimit :
    Tendsto (density 12) atTop (𝓝 (answer 12)) := Assembly.at12 (Construct.reduction (by decide)) (Construct.packing (by decide))

#print axioms check71
#print axioms check81
#print axioms checkWeights
#print axioms checkTwelve
#print axioms checkLimit
