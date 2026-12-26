module
public import RepeatLift
@[expose] public section
namespace BES.Construct
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {I J : Finset α} {X : α → Finset ℕ} {B : α → Fam ℕ} {i : α}
open Seeds
variable {E L A : α → System} {k d β : ℕ} {S : System}

def safeCopies (k : ℕ) (E L : α → System) (J : Finset α) :=
  J.Nonempty → J.card ≤ k →
    vol (verts E) J + 2 ≤ 2*J.card + (J.biUnion (verts E)).card ∧
    (2 ≤ J.card → vol (verts E) J + 2 = 2*J.card + (J.biUnion (verts E)).card →
      J.card + (J.biUnion (unpaid E L)).card ≤ vol (unpaid E L) J + 1)

def failures (k : ℕ) (E L : α → System) (I : Finset α) :=
  I.powerset.filter (fun J => ¬ safeCopies k E L J)

lemma deletion (h : ∀ i ∈ I, Valid k d β (E i) (L i)) :
    ∃ M ⊆ I, I.card ≤ M.card + (failures k E L I).card ∧ Batch k d β M E L := by
  let F := failures k E L I
  have nonempty : ∀ J ∈ F, J.Nonempty := by
    intro J m
    by_contra g
    exact (mem_filter.mp m).2 (fun n => (g n).elim)
  let hit := fun J : Finset α => if n : J.Nonempty then ({n.choose} : Finset α) else ∅
  let D := F.biUnion hit
  have cost : D.card ≤ F.card := by
    have u : D.card ≤ ∑ J ∈ F, (hit J).card := card_biUnion_le
    have w : ∀ J ∈ F, (hit J).card = 1 := by
      intro J m
      simp [hit,nonempty J m]
    simpa only [sum_congr (s₁:=F) rfl w,sum_const,smul_eq_mul,mul_one] using u
  have g : ∀ J ⊆ I \ D, safeCopies k E L J := by
    intro J s
    by_contra bad
    have m : J ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (s.trans sdiff_subset),bad⟩
    have n := nonempty J m
    have x : n.choose ∈ D := mem_biUnion.mpr ⟨J,m,by simp [hit,n]⟩
    exact (mem_sdiff.mp (s n.choose_spec)).2 x
  refine ⟨I \ D,sdiff_subset,?_,fun _ t => h _ (mem_sdiff.mp t).1,
    fun _ s n l => (g _ s n l).1,fun J s c l => ?_⟩
  · have r := card_sdiff_add_card_inter I D
    have t := card_le_card (inter_subset_right (s₁:=I) (s₂:=D))
    change I.card ≤ (I \ D).card + F.card
    omega
  exact (g J s (card_pos.mp (by omega)) l).2 c

def Profitable (k d : ℕ) :=
  ∀ β, 2 ≤ β → ∀ F P, Valid k d β F P → ∀ δ : ℝ, 0 < δ →
    ∃ (I : Finset ℕ) (E L : ℕ → System),
    (∀ i ∈ I, Valid k d β (E i) (L i)) ∧ (∀ i ∈ I, (E i).card = F.card) ∧
    (∀ i ∈ I, (L i).card = P.card) ∧
    ((I.biUnion (unpaid E L)).card:ℝ) + δ*(failures k E L I).card < δ*I.card

theorem sampleByDeletion (p : Profitable k d) : Sampling k d := by
  intro b hb F P v δ pos
  obtain ⟨M,C,R,h,t,u,c⟩ := p b hb F P v δ pos
  obtain ⟨N,s,l,g⟩ := deletion h
  have x : (M.card:ℝ) ≤ (N.card:ℝ) + (failures k C R M).card := by exact_mod_cast l
  have y := mul_le_mul_of_nonneg_left x pos.le
  have z : ((N.biUnion (unpaid C R)).card:ℝ) ≤ ((M.biUnion (unpaid C R)).card:ℝ) := by
    exact_mod_cast card_le_card (biUnion_subset_biUnion_of_subset_left (unpaid C R) s)
  refine ⟨N,C,R,?_,g,fun _ m => t _ (s m),fun _ m => u _ (s m),by linarith⟩
  by_contra! e
  rw [e,card_empty,Nat.cast_zero] at y
  linarith [Nat.cast_nonneg (α:=ℝ) (M.biUnion (unpaid C R)).card]

end
end BES.Construct
end
