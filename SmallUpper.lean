module
public import SmallBranch
public import SmallTotal
@[expose] public section
namespace BES.Small
open Finset Block Incidence GlobalCount
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α] {k n t i j : ℕ}
  {G B C D E A S T X Y R W : Fam α} {e f g p q z : Finset α}
  {I J : Finset (Fam α)}

lemma branchPrice (a : Adm k G) (hk : k = 4 ∨ k = 6) (b : Component G B) :
    cost k*B.card + (∑ e ∈ B, allowance k G e) ≤
      (∑ p ∈ shadow B, front k G p) + ∑ D ∈ diamonds B, due k G D := by
  have u := (small a b (by omega)).1
  have s := (branchCount a b.conn b.sub u.le).2.1
  have p := card_pos.mpr (branchNE b.conn)
  have z := branchSupply a hk b
  apply le_trans _ (Nat.add_le_add_left z _)
  by_cases one : B.card = 1
  · obtain ⟨e,rfl⟩ := card_eq_one.mp one
    rw [sum_singleton,card_singleton]
    by_cases t : Rich G e
    · have y : ∀ q ∈ shadow {e}, front k G q = unit k := by
        intro q m
        obtain ⟨_,f,n,r⟩ := sh.mp m
        rw [mem_singleton] at n
        subst f
        exact ite_eq_left ⟨e,singleton_subset_iff.mp b.sub,r,t⟩
      rw [sum_congr rfl y,sum_const,smul_eq_mul,s,card_singleton,allowance,ite_eq_left ⟨b,t⟩]
      rcases hk with rfl|rfl <;> decide
    have y : ∀ q ∈ shadow {e}, low k ≤ front k G q := by
      intro q _
      unfold front low unit
      split_ifs <;> omega
    apply le_trans _ (Nat.add_le_add_right (sum_le_sum y) _)
    rw [sum_const,smul_eq_mul,s,card_singleton,allowance,ite_eq_right (show ¬ (Component G {e} ∧ Rich G e) from fun w => t w.2)]
    rcases hk with rfl|rfl <;> decide
  have r : 2 ≤ B.card := by omega
  have y : ∀ q ∈ shadow B, front k G q = unit k := by
    intro q m
    obtain ⟨_,e,n,v⟩ := sh.mp m
    exact ite_eq_left ⟨e,b.sub n,v,richIn a (by omega) b r n⟩
  rw [sum_eq_zero (fun _ h => allowanceZero a b r h),sum_congr rfl y,sum_const,smul_eq_mul,s]
  rcases hk with rfl|rfl <;> unfold rate unit cost <;> split_ifs <;> omega

lemma totalDemand (a : Adm k G) (hk : k = 4 ∨ k = 6) :
    cost k*G.card + (∑ e ∈ G, allowance k G e) ≤
      (∑ p ∈ shadow G, front k G p) + ∑ D ∈ diamonds G, due k G D := by
  have parts : (branches G : Set (Fam α)).PairwiseDisjoint id := fun _ h _ t n =>
    apart a (branchMem.mp h) (branchMem.mp t) n
  have join : (branches G).biUnion id = G := by
    apply Subset.antisymm (biUnion_subset.mpr (fun B h => (branchMem.mp h).sub))
    intro e h
    obtain ⟨B,b,m⟩ := componentExists a h
    exact mem_biUnion.mpr ⟨B,branchMem.mpr b,m⟩
  have edges : G.card = ∑ B ∈ branches G, B.card :=
    (congrArg card join.symm).trans (card_biUnion parts)
  have pays : (∑ e ∈ G, allowance k G e) =
      ∑ B ∈ branches G, ∑ e ∈ B, allowance k G e := by
    have y := sum_biUnion (f:=allowance k G) parts
    rwa [join] at y
  have sd : (branches G : Set (Fam α)).PairwiseDisjoint shadow := by
    intro B h D t n
    exact disjoint_left.mpr fun _ x y => n (Incidence.unique (branchMem.mp h) (branchMem.mp t) x y)
  have dd : (branches G : Set (Fam α)).PairwiseDisjoint diamonds := by
    intro B h D t n
    apply disjoint_left.mpr
    intro E x y
    obtain ⟨e,m⟩ := (dm.mp x).2.1.1
    exact disjoint_left.mp (parts h t n) ((dm.mp x).1 m) ((dm.mp y).1 m)
  have total := sum_le_sum (s:=branches G) (fun B h => branchPrice a hk (branchMem.mp h))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← edges,← pays,← sum_biUnion sd,
    ← sum_biUnion dd] at total
  apply total.trans
  exact Nat.add_le_add (sum_le_sum_of_subset (biUnion_subset.mpr
    (fun _ h => shadowMono (branchMem.mp h).sub))) (sum_le_sum_of_subset
    (biUnion_subset.mpr (fun _ h => dmMono (branchMem.mp h).sub)))

theorem finite46 (a : Adm k G) (hk : k = 4 ∨ k = 6) :
    cost k * G.card ≤ unit k * (pairs G (k/2)).card :=
  Nat.le_of_add_le_add_right ((totalDemand a hk).trans (totalBudget a hk))

theorem finite6 (a : Adm 6 G) : 165 * G.card ≤ 61 * (pairs G 3).card :=
  finite46 a (.inr rfl)

theorem finite4 (a : Adm 4 G) : 18 * G.card ≤ 7 * (pairs G 2).card :=
  finite46 a (.inl rfl)

#print axioms finite6
#print axioms finite4

end
end BES.Small
end
