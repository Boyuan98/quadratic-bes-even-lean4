module
public import Seeds
public import Theorem61
@[expose] public section
/-! The first lift for odd k starts with one diamond.
    Its two triples cover five pairs. -/
namespace BES.Templates
open Finset Seeds Block LinkCount Six
open scoped Classical
noncomputable section
variable {k : ℕ}

def twoEdges : System := {{0,1,2},{0,1,3}}
def fivePairs : System := {{0,1},{0,2},{0,3},{1,2},{1,3}}

lemma diamondCounts : twoEdges.card = 2 ∧ fivePairs.card = 5 := by decide +kernel

lemma diamondSeed (k : ℕ) : Valid k 2 1 twoEdges fivePairs := by
  have small : ∀ S ∈ twoEdges.powerset, 0 < S.card →
      S.card + 2 ≤ (V S).card ∧ (S.card ≤ 1 → (V S).powersetCard 2 ⊆ fivePairs) := by
    decide +kernel
  refine ⟨?_,card_pos.mp (by rw [diamondCounts.1];decide),?_,?_,?_,?_⟩
  · exact (by decide +kernel : ∀ e ∈ twoEdges, e.card = 3)
  · exact (by decide +kernel : ∀ p ∈ fivePairs, p.card = 2 ∧ p ⊆ V twoEdges)
  · exact fun S s t _ => (small S (mem_powerset.mpr s) (card_pos.mpr t)).1
  · intro S s _ _ hi
    have := (card_le_card s).trans diamondCounts.1.le
    omega
  exact fun S s t _ => (small S (mem_powerset.mpr s) (card_pos.mpr t.1)).2

lemma threeSeed : Adm 3 twoEdges ∧ pairs twoEdges 1 ⊆ fivePairs := by
  have v := diamondSeed 3
  refine ⟨⟨v.triple,?_⟩,?_⟩
  · intro S s n l
    have := (card_le_card s).trans diamondCounts.1.le
    exact ⟨v.sparse _ s n l,by omega⟩
  intro p i
  obtain ⟨j,b,pc,S,s,t,e,u⟩ := memPairs.mp i
  exact v.paid S s t (by omega) (by omega) (mem_powersetCard.mpr ⟨u,pc⟩)

lemma strictOdd {α : Type} [DecidableEq α] {G : Fam α} (a : Adm k G)
    (hk : 4 ≤ k) (n : G.Nonempty) : 5*G.card < 2*(pairs G (k/2)).card := by
  have v : near G ⊆ pairs G (k/2) := by
    rw [← short]
    exact monoPairs Subset.rfl (by omega)
  exact (GlobalCount.finite a (by omega) n).trans (Nat.mul_le_mul_left 2 (card_le_card v))

end
end BES.Templates
end
