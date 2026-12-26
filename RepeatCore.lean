module
public import Repeat
@[expose] public section
namespace BES.Construct
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {I J : Finset α} {X : α → Finset ℕ} {B : α → Fam ℕ} {i : α}

lemma noIsolated (fit : Fits X B I) (thin : Thin X I) (two : 2 ≤ I.card)
    (many : I.card + (I.biUnion B).card ≤ vol B I + 1) (h : i ∈ I) :
    ∃ p ∈ B i, p ∈ (I.erase i).biUnion B := by
  by_contra! bad
  have d := disjoint_left.mpr bad
  have e := card_erase_add_one h
  have s : I.erase i ⊆ I := erase_subset _ _
  have y := repeatBound (X:=X) (B:=B) (I:=I.erase i)
    (fun _ u => fit _ (s u)) (fun _ u => thin _ (u.trans s))
    (card_pos.mp (by omega))
  have t : vol B I = (B i).card + vol B (I.erase i) := by
    conv => lhs; rw [← insert_erase h]
    exact sum_insert (notMem_erase _ _)
  have z : (I.biUnion B).card = (B i).card + ((I.erase i).biUnion B).card := by
    conv => lhs; rw [← insert_erase h,biUnion_insert,card_union_of_disjoint d]
  omega

variable {Y : α → Finset ℕ}

lemma shrinkStep (s : ∀ a ∈ insert i J, Y a ⊆ X a) (n : i ∉ J)
    (r : vol Y J + (J.biUnion X).card ≤ vol X J + (J.biUnion Y).card) :
    vol Y (insert i J) + ((insert i J).biUnion X).card ≤
      vol X (insert i J) + ((insert i J).biUnion Y).card ∧
    (vol Y (insert i J) + ((insert i J).biUnion X).card =
      vol X (insert i J) + ((insert i J).biUnion Y).card →
      X i ∩ J.biUnion X ⊆ Y i) := by
  have u : J.biUnion Y ⊆ J.biUnion X := biUnion_subset.mpr fun a h x m =>
    mem_biUnion.mpr ⟨a,h,s _ (mem_insert_of_mem h) m⟩
  have sub := inter_subset_inter (s i (mem_insert_self _ _)) u
  have l := card_le_card sub
  have x := card_union_add_card_inter (X i) (J.biUnion X)
  have y := card_union_add_card_inter (Y i) (J.biUnion Y)
  simp only [vol,sum_insert n,biUnion_insert] at r ⊢
  refine ⟨by omega,fun e => ?_⟩
  exact (eq_of_subset_of_card_le sub (by omega)).ge.trans inter_subset_left

lemma shrink (s : ∀ i ∈ I, Y i ⊆ X i) :
    vol Y I + (I.biUnion X).card ≤ vol X I + (I.biUnion Y).card := by
  induction I using Finset.induction_on with
  | empty => simp [vol]
  | @insert i J n ih => exact (shrinkStep s n (ih (fun _ h => s _ (mem_insert_of_mem h)))).1

lemma retains (s : ∀ i ∈ I, Y i ⊆ X i)
    (eq : vol Y I + (I.biUnion X).card = vol X I + (I.biUnion Y).card) (h : i ∈ I) :
    X i ∩ (I.erase i).biUnion X ⊆ Y i := by
  have u := shrink (I:=I.erase i) (X:=X) (Y:=Y) (fun _ t => s _ (mem_of_mem_erase t))
  have v : ∀ j ∈ insert i (I.erase i), Y j ⊆ X j := by rwa [insert_erase h]
  exact (shrinkStep v (notMem_erase _ _) u).2 (by rwa [insert_erase h])

end
end BES.Construct
end
