module
public import SixMax
@[expose] public section
namespace BES.Six
open Finset Block Chains Reserve TypeA TypeB Incidence Growth GlobalCount Charge LinkCount
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}
variable {C I L : Finset (Fam α)} {M P U Z H E : Fam α}
open External
variable {m n i j r d : ℕ} {b : Pack α} {D₁ D₂ : Finset (Pack α)}

variable {f g : Finset α → Fam α}

def row (B : Fam α) (f g : Finset α → Fam α) (P Q : Fam α) :=
  B ∪ (P.biUnion f ∪ Q.biUnion g)

lemma rowMono {Q : Fam α} (h : P ⊆ M) (u : Q ⊆ Z) : row B f g P Q ⊆ row B f g M Z :=
  union_subset_union Subset.rfl (union_subset_union (biUnion_subset_biUnion_of_subset_left f h)
    (biUnion_subset_biUnion_of_subset_left g u))

lemma assemble (o : Outside k d H B G) {Q : Fam α} (sub : Q ⊆ P)
    (choices : ∀ p ∈ P, OnPair B G p (f p) ∧ (f p).card = 4 ∧ f p ⊆ g p ∧
        OnPair B G p (g p) ∧ (g p).card = r)
    (size : (P.card-Q.card)*4 + Q.card*r = n)
    (l : B.card+n ≤ k) :
    row B f g P Q ⊆ H ∧ Tight (row B f g P Q) ∧ (row B f g P Q).card = B.card+n ∧ B.card+n < k := by
  classical
  let w := fun p => if p ∈ Q then g p else f p
  have data : ∀ p ∈ P, OnPair B G p (w p) ∧ (w p).card = if p ∈ Q then r else 4 := by
    intro p h
    obtain ⟨x,y,_,u,v⟩ := choices p h
    unfold w
    split
    · exact ⟨u,v⟩
    · exact ⟨x,y⟩
  have sum : ∑ p ∈ P, (w p).card = n := by
    have a : ∀ p ∈ P \ Q, (w p).card = 4 := fun p h =>
      ((data p (mem_sdiff.mp h).1).2.trans (ite_eq_right (mem_sdiff.mp h).2))
    have b : ∀ p ∈ Q, (w p).card = r := fun p h =>
      ((data p (sub h)).2.trans (ite_eq_left h))
    rw [← sum_sdiff sub,sum_congr rfl a,sum_congr rfl b,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,card_sdiff_of_subset sub,size]
  have sep : (P : Set (Finset α)).PairwiseDisjoint w := by
    intro p i q j ne
    have s : ({p,q} : Fam α) ⊆ P := insert_subset i (singleton_subset_iff.mpr j)
    have u := sum_le_sum_of_subset s (f := fun x => (w x).card)
    rw [sum_pair ne,sum] at u
    have h := (data p i).1
    have t := (data q j).1
    exact separate o.adm o.block (h.sub.trans o.rest) (t.sub.trans o.rest) o.tight h.tight t.tight
      (Disjoint.mono_right h.sub o.sep) (Disjoint.mono_right t.sub o.sep) (by omega)
      h.pc t.pc ne h.covers h.inside t.covers t.inside
  have inc : P.biUnion w ⊆ G := biUnion_subset.mpr fun p i => (data p i).1.sub
  have c : (P.biUnion w).card = n := (card_biUnion sep).trans sum
  have z : (V (P.biUnion w) \ V B).card ≤ n := by
    have u : V (P.biUnion w) \ V B ⊆ P.biUnion (fun p => V (w p) \ V B) := by
      intro x i
      obtain ⟨v,t⟩ := mem_sdiff.mp i
      obtain ⟨e,m,y⟩ := mem_biUnion.mp v
      obtain ⟨p,h,b⟩ := mem_biUnion.mp m
      exact mem_biUnion.mpr ⟨p,h,mem_sdiff.mpr ⟨edgeV b y,t⟩⟩
    apply (card_le_card u).trans
    apply card_biUnion_le.trans
    rw [← sum]
    apply sum_le_sum
    intro p i
    have h := (data p i).1
    have y := card_le_card (subset_inter h.inside h.covers)
    rw [h.pc] at y
    rw [card_sdiff,h.tight.2];omega
  have eq : row B f g P Q = B ∪ P.biUnion w := by
    unfold row
    congr 1
    apply Subset.antisymm
    · apply union_subset
      · apply biUnion_subset.mpr
        intro p i
        apply Subset.trans _ (subset_biUnion_of_mem w i)
        unfold w
        split
        · exact (choices p i).2.2.1
        · exact Subset.rfl
      apply biUnion_subset.mpr
      intro p h
      exact (show g p ⊆ w p by simp [w,h]).trans (subset_biUnion_of_mem w (sub h))
    apply biUnion_subset.mpr
    intro p i
    unfold w
    split
    · rename_i h
      exact (subset_biUnion_of_mem g h).trans subset_union_right
    exact (subset_biUnion_of_mem f i).trans subset_union_left
  rw [eq]
  obtain ⟨t,y⟩ := extendOutside o inc c z l
  exact ⟨union_subset o.block (inc.trans o.rest),t,
    by rw [card_union_of_disjoint (Disjoint.mono_right inc o.sep),c],y⟩

end BES.Six
end
