module
public import TileRule
public import TileCert
@[expose] public section
namespace BES.Tile
open Finset Block Seeds
variable {k : ℕ} {S T A B E : System} {p X e : Finset ℕ}
section
variable {d : Step} {t : Table}

lemma Sound.adm (v : Sound t k) : Adm k t.edges := by
  refine ⟨v.edges,fun S s n _ => ?_⟩
  have l := v.sparse S s n
  refine ⟨l,fun e => ?_⟩
  by_contra! h
  exact v.avoid _ s ⟨n,by omega⟩ e

lemma Sound.bound (v : Sound t k) (hk : k = 4 ∨ k = 6) :
    pairs t.edges (k/2) ⊆ t.charge k := by
  classical
  intro p h
  obtain ⟨_,j,l,c,S,s,i,e,u⟩ := mem_filter.mp h
  have q := card_pos.mpr i.1
  refine mem_biUnion.mpr ⟨V S,?_,mem_powersetCard.mpr ⟨u,c⟩⟩
  by_cases z : S.card = 1
  · exact mem_union_left _ (mem_union_left _ (sizeOne s z))
  by_cases y : S.card = 2
  · exact mem_union_left _ (mem_union_right _ (v.two _ s i y))
  rw [ite_eq_left (show k = 6 by omega)]
  exact mem_union_right _ (v.three _ s i (by omega))

theorem verified {l : List Step} {n a b : ℕ} (hk : k = 4 ∨ k = 6)
    (v : Sound t k) (c : t.check k n a b l = true) :
    ∃ F P : System, Adm k F ∧ (V F).card = n ∧ F.card = a ∧ P.card = b ∧
      pairs F (k/2) ⊆ P := by
  induction l generalizing t with
  | nil =>
    rw [Table.check] at c
    obtain ⟨x,y,z⟩ := of_decide_eq_true c
    exact ⟨_,_,v.adm,x,y,z,v.bound hk⟩
  | cons d l ih =>
    rw [Table.check,Bool.and_eq_true] at c
    exact ih (v.step hk c.1) c.2

theorem four : ∃ F P : System, Adm 4 F ∧ (V F).card = 9 ∧ F.card = 7 ∧ P.card = 18 ∧
    pairs F 2 ⊆ P := verified (.inl rfl) (initial (.inl rfl)) cert4

theorem six : ∃ F P : System, Adm 6 F ∧ (V F).card = 63 ∧ F.card = 61 ∧ P.card = 165 ∧
    pairs F 3 ⊆ P := verified (.inr rfl) (initial (.inr rfl)) cert6

#print axioms four
#print axioms six

end
end BES.Tile
end
