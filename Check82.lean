import Lemma82
open BES BES.Block Finset
open scoped Classical
variable {α : Type} [DecidableEq α] {G C : Fam α}

-- Independent spelling of U using only the original definition of Witness.
noncomputable def missing (C : Fam α) :=
  ((V C).powersetCard 2).filter (fun p => ¬ Witness C p 1 ∧ ¬ Witness C p 2)

theorem check82 (a : Adm 12 G) (sub : C ⊆ G) (t : Tight C) :
    (C.card = 4 → (missing C).card ≤ 4) ∧ (C.card = 6 → (missing C).card ≤ 12) := by
  have eq : missing C = U C := by
    ext p
    simp only [missing,mem_filter,U,mem_sdiff,nr,not_or]
  rw [eq]
  exact lemma82 a sub t

#check @BES.Block.shadowCount
#check @BES.Block.forestCount
#check @BES.Block.lemma82
#print axioms BES.Block.lemma82
#print axioms check82
