module
public import PaperValue
public import TileValid
public import SmallUpper
@[expose] public section
namespace BES
open Finset Filter Topology Seeds Construct
open scoped Classical
noncomputable section
variable {k n m d β : ℕ}

lemma finiteTwo {α : Type} [DecidableEq α] {G : Fam α} (a : Adm 2 G) :
    3*G.card ≤ (pairs G 1).card := by
  have d : (G : Set (Finset α)).PairwiseDisjoint (fun e => e.powersetCard 2) := by
    intro e he f hf n
    apply disjoint_left.mpr
    intro p x y
    obtain ⟨u,c⟩ := mem_powersetCard.mp x
    have t := Block.diamond a he hf n (by decide) c u (mem_powersetCard.mp y).1
    have s := insert_subset he (singleton_subset_iff.mpr hf)
    have hi := (a.2 _ s t.1 (card_pair n).le).2 (card_pair n)
    have l := t.2
    omega
  have sub : G.biUnion (fun e => e.powersetCard 2) ⊆ pairs G 1 := by
    intro p m
    obtain ⟨e,h,i⟩ := mem_biUnion.mp m
    obtain ⟨s,c⟩ := mem_powersetCard.mp i
    exact Small.marked (singleton_subset_iff.mpr h) (Block.singleT (a.1 e h))
      (card_singleton _).le (by rwa [Block.singleV]) c
  have y := card_le_card sub
  have z : ∀ e ∈ G, (e.powersetCard 2).card = 3 := by
    intro e h
    rw [card_powersetCard,a.1 _ h];decide
  rwa [card_biUnion d,sum_congr rfl z,sum_const,smul_eq_mul,mul_comm] at y

theorem piTwo : piBES 2 = 1/6 := by
  apply le_antisymm _ (limitFloor (by decide))
  rw [show (1:ℝ)/6 = 1/(2*3) by norm_num]
  apply finiteUpper (by norm_num)
  intro n G a
  exact_mod_cast (finiteTwo a).trans (Assembly.pairCount G 1)

theorem piFour : piBES 4 = 7/36 := by
  apply le_antisymm
  · rw [show (7:ℝ)/36 = 1/(2*(18/7)) by norm_num]
    apply finiteUpper (by norm_num)
    intro n G a
    have p : 18*(G.card:ℝ) ≤ 7*(n.choose 2:ℝ) := by
      exact_mod_cast (Small.finite4 a).trans (Nat.mul_le_mul_left _ (Assembly.pairCount G 2))
    linarith
  obtain ⟨F,P,a,_,e,j,s⟩ := Tile.four
  have y := paidRatio (by decide) a (card_pos.mp (by omega)) s
  rw [e,j] at y
  norm_num at y ⊢
  exact y

theorem piSix : piBES 6 = 61/330 := by
  apply le_antisymm
  · rw [show (61:ℝ)/330 = 1/(2*(165/61)) by norm_num]
    apply finiteUpper (by norm_num)
    intro n G a
    have p : 165*(G.card:ℝ) ≤ 61*(n.choose 2:ℝ) := by
      exact_mod_cast (Small.finite6 a).trans (Nat.mul_le_mul_left _ (Assembly.pairCount G 3))
    linarith
  obtain ⟨F,P,a,_,e,j,s⟩ := Tile.six
  have y := paidRatio (by decide) a (card_pos.mp (by omega)) s
  rw [e,j] at y
  norm_num at y ⊢
  exact y

theorem theorem93 (hm : 1 ≤ m) :
    piBES (6*m) ≤ piBES 6 ∧ piBES 6 = 61/330 ∧ (61:ℝ)/330 < 3/16 := by
  have hk : 2 ≤ 6*m := by omega
  have q := (theorem21 (by decide : 2 ≤ 6)).1
  rw [piSix] at q
  obtain ⟨x,t,l,b⟩ := Nine.theorem93 hm (reduction hk) (reduction (by decide)) (packing (by decide)) q
  rw [tendsto_nhds_unique (theorem21 hk).1 t,piSix]
  exact ⟨l,rfl,b⟩

theorem allEven (k : ℕ) (hk : 2 ≤ k) (e : Even k) :
    Tendsto (density k) atTop
      (𝓝 (if k = 2 then 1/6 else if k = 4 then 7/36 else if k = 6 then 61/330 else answer k)) := by
  have y := (theorem21 hk).1
  split_ifs with a b c
  · subst k; rwa [piTwo] at y
  · subst k; rwa [piFour] at y
  · subst k; rwa [piSix] at y
  exact theorem11 _ (by obtain ⟨i,t⟩ := e;omega) e

#print axioms piSix
#print axioms theorem93
#print axioms allEven

end
end BES
end
