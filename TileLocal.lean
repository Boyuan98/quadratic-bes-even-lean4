module
public import Diamond
@[expose] public section
namespace BES.Tile
open Finset Block Seeds
variable {k : ℕ} {S T A B E : System} {p X e : Finset ℕ}
section

def Sparse (E : System) := ∀ S ⊆ E, S.Nonempty → S.card+2 ≤ (V S).card

lemma localStep (d : Diamond.Add E ∅ B p X) (s : S ⊆ B) (n : S.Nonempty) :
    S.card+2 ≤ (V S).card := by
  have z := (card_le_card s).trans d.size.le
  by_cases c : S.card = 2
  · have y := eq_of_subset_of_card_le s (by rw [d.size,c])
    rw [y,d.size,Diamond.four d]
  have l := card_pos.mpr n
  obtain ⟨e,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  rw [card_singleton,singleV,d.tr _ (singleton_subset_iff.mp s)]

lemma sparseStep (a : Sparse E) (d : Diamond.Add E ∅ B p X) : Sparse (E ∪ B) := by
  intro S s n
  by_cases h : S ⊆ E
  · exact a S h n
  by_cases m : S ⊆ B
  · exact localStep d m n
  obtain ⟨A,u,T,v,e,_,_,c,w,b⟩ := Diamond.split d s h m
  have z := a A u e
  have t := (card_le_card v).trans d.size.le
  have y := card_le_card w
  omega

lemma splitStep (a : Sparse E) (d : Diamond.Add E ∅ B p X)
    (s : S ⊆ E ∪ B) (l : ¬ S ⊆ E) (m : ¬ S ⊆ B) (t : Tight S) :
    ∃ A ⊆ E, Tight A ∧ S.card = A.card + 2 ∧ p ⊆ V A ∧ V S = V A ∪ X := by
  obtain ⟨A,h,T,u,e,_,eq,c,v,cv⟩ := Diamond.split d s l m
  have b := card_le_card v
  have z := a A h e
  have n := card_le_card u
  have y := d.size
  have x := t.2
  have tw := eq_of_subset_of_card_le u (by omega)
  subst T
  have ta : Tight A := ⟨e,by omega⟩
  have ve := eq_of_subset_of_card_le v (by omega)
  have w : V B ⊆ V S := monoV (by rw [eq];exact subset_union_right)
  rw [d.support,← ve] at w
  have pp : p ⊆ V A := fun _ hx => (mem_union.mp (w (mem_union_left _ hx))).resolve_right
    (disjoint_left.mp d.fresh (d.pin hx))
  exact ⟨A,h,ta,by omega,pp,ve.symm⟩

lemma sizeOne (s : S ⊆ E) (l : S.card = 1) : V S ∈ E := by
  obtain ⟨e,rfl⟩ := card_eq_one.mp l
  rw [singleV]
  exact singleton_subset_iff.mp s

end
end BES.Tile
end
