module
public import TemplateCore
public import TemplateRestore
public import RevisionSix
@[expose] public section
/-! A strict inequality for every nonempty finite template at multiples
    of six, with the separate estimate for eighteen. -/
namespace BES.Templates
open Finset Block Incidence Six LinkCount Nine External Seven Eight
open Revision Revision.Restore Revision.Eighteen
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {H G B : Fam α} {C : Finset (Fam α)} {m : ℕ}

lemma emptyLoss (a : Adm 18 H) (f : Strip H ∅ C 6) (x : B ∈ C) :
    ∑ p ∈ allP B, deduction ∅ C B p ≤ 1 := by
  have t : cnt (allP B) (mate C B) ≤ 1 := by
    apply cntOne
    rintro _ u ⟨_,v,j,w⟩ _ i ⟨_,k,l,h⟩ n
    exact n (matching a f x v k j l u w i h).2
  have z : cnt (allP B) (· ∈ pairs (∅ : Fam α) 4) = 0 := by
    apply cntZero
    intro p _ y
    obtain ⟨_,_,_,_,s,h,_⟩ := memPairs.mp y
    exact not_nonempty_empty (h.1.mono s)
  unfold deduction
  rw [sum_add_distrib,sumFee,sumFee]
  change 2*cnt (allP B) (· ∈ pairs (∅ : Fam α) 4) + _ ≤ _
  omega

theorem strict18 (a : Adm 18 H) (n : H.Nonempty) :
    11*H.card < 4*(pairs H 6).card := by
  obtain ⟨G,C,f⟩ := strip H 6
  have sub : ∀ B ∈ C, B ⊆ H := fun _ x => (f.block _ x).sub
  have inc := sum_le_sum (s:=allP H) (fun p _ => pointwise a f p)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sumPairs f.sub,sumPairs Subset.rfl,
    transposeCard sub (i:=28) (fun _ x => (f.block _ x).count),transposeCost sub] at inc
  have loss := sum_le_sum (s:=C) fun _ x => budget a f x
  rw [sum_const,smul_eq_mul] at loss
  have t := f.count
  rcases G.eq_empty_or_nonempty with rfl|ne
  · have e := sum_le_sum (s:=C) fun _ x => emptyLoss a f x
    rw [sum_const,smul_eq_mul] at e
    have := card_pos.mpr n
    rw [card_empty] at t
    omega
  have h := strictCore (restricted a f.sub) (by decide) (by decide) f.stop ne
  omega

lemma halfWeights (hm : 2 ≤ m) {M : Fam α} (marks : ∀ p ∈ M, Nested G p) :
    ∀ p, SixCase.wt (near G) (pairs G 3) M p ≠ 0 → p ∈ pairs G (6*m/2) := by
  intro p pos
  by_contra out
  have n1 : p ∉ near G := fun v => out (monoPairs Subset.rfl (by omega) (near3 v))
  have n2 : p ∉ pairs G 3 := fun v => out (monoPairs Subset.rfl (by omega) v)
  have n3 : p ∉ M := fun v => out (memPairs.mpr ⟨4,by omega,(marks p v).four⟩)
  exact pos (by simp [SixCase.wt,n1,n2,n3])

theorem strict62 (a : Adm (6*m) H) (hm : 2 ≤ m) (n : H.Nonempty) :
    11*H.card < 4*(pairs H (6*m/2)).card := by
  by_cases ne : m=3
  · subst m
    exact (strict18 a n).trans_le
      (Nat.mul_le_mul_left 4 (card_le_card (monoPairs Subset.rfl (by decide))))
  obtain ⟨l,s⟩ := terminates true 6 m H
  by_cases empty : l = []
  · subst l
    have no : NoSix H := noTightD hm s
    exact (strictCore a (by omega) (dvd_mul_right 6 m) no n).trans_le
      (Nat.mul_le_mul_left 4 (card_le_card (monoPairs Subset.rfl (by omega))))
  obtain ⟨M,marks,wt⟩ := SixCase.initial (restricted a (afterSub H l)) hm (noTightD hm s)
  have pay := strictRestore a (by omega) s empty wt (halfWeights hm marks) (totalGain a s
    (fun _ sub _ h tail => SixCase.paySix (restricted a sub) h ne tail marks))
  have c : 11*(H.card:ℝ) < 4*((pairs H (6*m/2)).card:ℝ) := by linarith
  exact_mod_cast c

end
end BES.Templates
end
