module
public import Coin
@[expose] public section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

variable {α γ : Type} [DecidableEq α] [DecidableEq γ] {U : Finset γ} {I J : Finset α}
  {p x δ : ℝ} {B : α → Finset γ} {D : Finset (Finset α)}

def pick (I : Finset α) (B : α → Finset γ) (S : Finset γ) (A : Finset α) :=
  I.filter fun i => i ∈ A ∧ B i ⊆ S

lemma pickSub (I : Finset α) (B : α → Finset γ) (S : Finset γ) (A : Finset α) :
    pick I B S A ⊆ I := filter_subset _ _

def trial (U : Finset γ) (I : Finset α) (x p : ℝ) (f : Finset γ → Finset α → ℝ) :=
  coin U x (fun S => coin I p (f S))

lemma trialAdd (U : Finset γ) (I : Finset α) (x p : ℝ) (f g : Finset γ → Finset α → ℝ) :
    trial U I x p (fun S A => f S A + g S A) = trial U I x p f + trial U I x p g := by
  simp only [trial,coinAdd]

lemma trialMul (U : Finset γ) (I : Finset α) (x p δ : ℝ) (f : Finset γ → Finset α → ℝ) :
    trial U I x p (fun S A => δ * f S A) = δ * trial U I x p f := by
  simp only [trial,coinMul]

lemma trialSum {ι : Type} (U : Finset γ) (I : Finset α) (x p : ℝ) (K : Finset ι)
    (f : ι → Finset γ → Finset α → ℝ) :
    trial U I x p (fun S A => ∑ j ∈ K, f j S A) = ∑ j ∈ K, trial U I x p (f j) := by
  unfold trial
  simp_rw [show ∀ S, coin I p (fun A => ∑ j ∈ K, f j S A) = ∑ j ∈ K, coin I p (f j S) from
    fun S => coinSum _ _ _ (fun j => f j S)]
  exact coinSum _ _ _ (fun j S => coin I p (f j S))

lemma trialAll (sub : ∀ i ∈ I, B i ⊆ U) (s : J ⊆ I) (x p : ℝ) :
    trial U I x p (fun S A => if J ⊆ pick I B S A then 1 else 0) =
    p^J.card*x^(J.biUnion B).card := by
  have r : ∀ S A, J ⊆ pick I B S A ↔ J ⊆ A ∧ J.biUnion B ⊆ S := by
    intro S A
    exact ⟨fun h => ⟨fun _ t => (mem_filter.mp (h t)).2.1,
      biUnion_subset.mpr (fun _ t => (mem_filter.mp (h t)).2.2)⟩,
      fun ⟨u,v⟩ _ t => mem_filter.mpr ⟨s t,u t,biUnion_subset.mp v _ t⟩⟩
  have y : ∀ S, coin I p (fun A => if J ⊆ A ∧ J.biUnion B ⊆ S then 1 else 0) =
      p^J.card*(if J.biUnion B ⊆ S then 1 else 0) := by
    intro S
    by_cases z : J.biUnion B ⊆ S
    · simp [z,coinAll p s]
    simp [z,coinConst]
  have u : J.biUnion B ⊆ U := biUnion_subset.mpr (fun _ t => sub _ (s t))
  unfold trial
  simp_rw [r,y]
  rw [coinMul,coinAll x u]

lemma trialSize (sub : ∀ i ∈ I, B i ⊆ U) (size : ∀ i ∈ I, (B i).card = b) (x p : ℝ) :
    trial U I x p (fun S A => ((pick I B S A).card:ℝ)) = I.card*(p*x^b) := by
  let f := fun i S A => if ({i} : Finset α) ⊆ pick I B S A then (1:ℝ) else 0
  have e : ∀ S A, ((pick I B S A).card:ℝ) = ∑ i ∈ I, f i S A := by
    intro S A
    simp only [f,pick,singleton_subset_iff,mem_filter,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 2
    ext i
    simp
  have u : ∀ i ∈ I, trial U I x p (f i) = p*x^b := by
    intro i h
    unfold f
    rw [trialAll sub (singleton_subset_iff.mpr h),card_singleton,pow_one,singleton_biUnion,size _ h]
  simp_rw [e]
  rw [trialSum _ _ _ _ _ f,sum_congr rfl u,sum_const,nsmul_eq_mul]

lemma trialBad (sub : ∀ i ∈ I, B i ⊆ U) (dsub : ∀ J ∈ D, J ⊆ I) (x p : ℝ) :
    trial U I x p (fun S A => ((D.filter (· ⊆ pick I B S A)).card:ℝ)) =
    ∑ J ∈ D, p^J.card*x^(J.biUnion B).card := by
  let f := fun J S A => if J ⊆ pick I B S A then (1:ℝ) else 0
  have e : ∀ S A, ((D.filter (· ⊆ pick I B S A)).card:ℝ) = ∑ J ∈ D, f J S A := by
    intro S A
    simp [f]
  simp_rw [e]
  rw [trialSum _ _ _ _ _ f]
  exact sum_congr rfl (fun J h => trialAll sub (dsub J h) x p)

theorem pickSaving (sub : ∀ i ∈ I, B i ⊆ U) (size : ∀ i ∈ I, (B i).card = b)
    (dsub : ∀ J ∈ D, J ⊆ I)
    (hx : 0 ≤ x) (lx : x ≤ 1) (hp : 0 ≤ p) (lp : p ≤ 1)
    (win : (U.card:ℝ)*x + δ*(∑ J ∈ D, p^J.card*x^(J.biUnion B).card) < δ*(I.card*(p*x^b))) :
    ∃ M ⊆ I, ((M.biUnion B).card:ℝ) + δ*(D.filter (· ⊆ M)).card < δ*M.card := by
  by_contra! no
  have t : trial U I x p (fun S A => δ*((pick I B S A).card:ℝ)) ≤
      trial U I x p (fun S A => (S.card:ℝ) + δ*((D.filter (· ⊆ pick I B S A)).card:ℝ)) := by
    apply coinMono hx lx
    intro S _
    apply coinMono hp lp
    intro A _
    have u : (pick I B S A).biUnion B ⊆ S := biUnion_subset.mpr
      (fun _ h => (mem_filter.mp h).2.2)
    exact (no _ (pickSub _ _ _ _)).trans (add_le_add_left (by exact_mod_cast card_le_card u) _)
  have c : trial U I x p (fun S _ => (S.card:ℝ)) = U.card*x := by
    simp only [trial,coinConst,coinCard]
  rw [trialMul,trialSize sub size,trialAdd,c,trialMul,trialBad sub dsub] at t
  exact (not_lt_of_ge t) win

end
end BES.Construct
end
