module
public import RepeatValid
public import LowerRoute
@[expose] public section
namespace BES.Construct
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {I J : Finset α} {X : α → Finset ℕ} {B : α → Fam ℕ} {i : α}
open Seeds
variable {E L A : α → System} {k d β : ℕ} {S : System}

def Sampling (k d : ℕ) :=
  ∀ β, 2 ≤ β → ∀ F P, Valid k d β F P → ∀ δ : ℝ, 0 < δ →
    ∃ (M : Finset ℕ) (C R : ℕ → System), M.Nonempty ∧ Batch k d β M C R ∧
      (∀ i ∈ M, (C i).card = F.card) ∧ (∀ i ∈ M, (R i).card = P.card) ∧
      ((M.biUnion (unpaid C R)).card:ℝ) ≤ δ*M.card

theorem lifting (hk : 2 ≤ k) (sample : Sampling k d) : Lift k d := by
  intro b hb F P v ε ep
  have e : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr v.ne
  obtain ⟨M,C,R,n,g,h,t,w⟩ := sample b hb F P v (ε/F.card) (div_pos ep e)
  obtain ⟨a,c⟩ := g.cost hk h t
  have valid := g.valid hk hb n
  have l : ((M.biUnion (shadowAll C)).card:ℝ) ≤
      (M.card:ℝ)*P.card + ((M.biUnion (unpaid C R)).card:ℝ) := by exact_mod_cast c
  refine ⟨_,_,valid,compareRate (m:=(M.card:ℝ)) ep e ?_ ?_ ?_ ?_ (l.trans (add_le_add_right w _))⟩
  · exact_mod_cast (show 1 ≤ P.card from paidPos v hk hb)
  · exact_mod_cast card_pos.mpr n
  · exact_mod_cast paidPos valid hk (by omega)
  exact_mod_cast a

theorem viaSampling
    (pack : ∀ k, 8 ≤ k → Even k → PackAll k)
    (h : ∀ k, 8 ≤ k → Even k → ∀ d, d = 3 ∨ d = 4 → ¬ d ∣ k → Sampling k d) :
    Theorem11 :=
  sufficient pack (fun k l e n => lifting (by omega) (h k l e 3 (.inl rfl) n))
    (fun k l e _ => lifting (by omega) (h k l e 4 (.inr rfl) (by omega)))

end
end BES.Construct
end
