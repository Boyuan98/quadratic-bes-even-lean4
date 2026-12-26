module
public import Counterexample

/- Two tests independent of both main proofs.  We keep exactly the same
   admissibility, tightness and internal witness definitions as Lemma 8.2. -/
@[expose] public section
namespace BES.Sharp82
open Finset Block Obstruction

def four : Fam ℕ := {{0,2,3},{1,2,3},{0,4,5},{1,4,5}}
def six : Fam ℕ := insert {0,6,7} (insert {1,6,7} four)

private theorem count {C : Fam ℕ} {j b : ℕ}
    (ok : check 12 C = true ∧ C.card = j ∧ 0 < C.card ∧ (V C).card = C.card + 2 ∧
            (scan C 2).card = b) :
    Adm 12 C ∧ Tight C ∧ C.card = j ∧ (near C).card = b ∧
    (U C).card = Nat.choose (j+2) 2 - b := by
  obtain ⟨ok,sz,ne,vt,h⟩ := ok
  rw [scan_eq,LinkCount.short] at h
  refine ⟨sound ok,⟨card_pos.mp ne,vt⟩,sz,h,?_⟩
  have sub : near C ⊆ (V C).powersetCard 2 := fun _ hp => mem_powersetCard.mpr (nv hp)
  rw [U,card_sdiff_of_subset sub,card_powersetCard,vt,sz,h]

set_option maxHeartbeats 6000000 in
theorem fourFacts : Adm 12 four ∧ Tight four ∧ four.card = 4 ∧
    (near four).card = 11 ∧ (U four).card = 4 := by
  exact count (C := four) (j := 4) (b := 11) (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem sixFacts : Adm 12 six ∧ Tight six ∧ six.card = 6 ∧
    (near six).card = 16 ∧ (U six).card = 12 := by
  exact count (C := six) (j := 6) (b := 16) (by decide +kernel)

/-- Both constants in Lemma 8.2 are attained. Compare with a block of any
    12-admissible system, without a restriction on the vertex type. -/
theorem sharp {α : Type} [DecidableEq α] {G C : Fam α} (a : Adm 12 G)
    (h : C ⊆ G) (t : Tight C) :
    (C.card = 4 → (U C).card ≤ (U four).card) ∧
    (C.card = 6 → (U C).card ≤ (U six).card) := by
  rw [fourFacts.2.2.2.2,sixFacts.2.2.2.2]
  exact lemma82 a h t

end BES.Sharp82
end
