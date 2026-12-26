import Lemma52
open BES BES.Block BES.Incidence Finset
variable {α : Type} [DecidableEq α] {G : Fam α} {k : ℕ}

-- Original hypotheses, and the actual bipartite vertex set.
theorem check52 (a : Adm k G) (hk : 8 ≤ k) (_even : Even k)
    (choose : Fam α → Finset α → Finset α → Prop) :
    ((selectedGraph G choose).induce (vertices G)).IsAcyclic :=
  lemma52_paper a (by omega) choose

-- Check extraction from a cycle without postulating disjointness or an orientation.
theorem checkExtraction (a : Adm k G) (hk : 2 ≤ k) {x : Vertex α}
    {w : (allPairs G).Walk x x} (c : w.IsCycle) :
    ∃ F ⊆ G, F.card = k ∧ (V F).card ≤ k + 2 ∧
      ∀ e ∈ F, ∃ B, Sum.inl B ∈ w.support ∧ e ∈ B :=
  cycleExtract (R := fun B p => p ∈ near B) a hk (fun _ _ _ h => h) c

#check @lemma52_paper
#check @check52
#check @checkExtraction
#print axioms check52
#print axioms checkExtraction
