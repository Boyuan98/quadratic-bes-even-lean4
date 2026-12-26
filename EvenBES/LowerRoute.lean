module
public import AvoidLimit
@[expose] public section
namespace BES.Construct
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B E : Fam α} {X : Finset α} {i j k n m : ℕ}

open Seeds

def PackAll (k : ℕ) : Prop :=
  ∀ G : System, Adm k G → G.Nonempty →
    Lower k ((G.card:ℝ)/(2*((pairs G (k/2)).card:ℝ)))

lemma pay (hk : 4 ≤ k) (pack : PackAll k) {F L : System} (a : Adm k F)
    (ne : F.Nonempty) (s : pairs F (k/2) ⊆ L) : Lower k (ratio F L / 2) := by
  have l : ((pairs F (k/2)).card : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast card_le_card s
  have p : (0 : ℝ) < ((pairs F (k/2)).card : ℝ) := by
    exact_mod_cast nonemptyPairs (by omega) a ne
  intro b hb
  apply pack F a ne b
  apply lt_of_lt_of_le hb
  unfold ratio
  rw [← div_mul_eq_div_div]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)

lemma liftLower {d : ℕ} {E J : System} (hk : 4 ≤ k) (nd : ¬ d ∣ k) (pack : PackAll k)
    (lift : Lift k d) (v : Valid k d 2 E J) : Lower k (ratio E J / 2) := by
  intro c l
  obtain ⟨b,F,L,bl,w,h⟩ := Seeds.iterate lift v k (ratio E J / 2-c) (sub_pos.mpr l)
  have sub : pairs F (k/2) ⊆ L := by
    intro p hp
    obtain ⟨_,j,t,r,S,s,u,e,y⟩ := mem_filter.mp hp
    exact w.paid S s u (by omega) (by omega) (mem_powersetCard.mpr ⟨y,r⟩)
  exact pay hk pack (Seeds.admissible hk nd w) w.ne sub c (by linarith)

lemma exactLower (hk : 8 ≤ k) (d : 12 ∣ k) (pack : PackAll k) : Lower k (answer k) := by
  obtain ⟨m,rfl⟩ := d
  have ev : Even (12*m) := ⟨6*m,by omega⟩
  obtain ⟨a,c,b,s⟩ := construct (n:=3*m) (by omega) ev (by omega)
  have ne := card_pos.mp (show 0 < (sys (full (3*m))).card by omega)
  have h := pay (by omega) pack a ne s
  unfold ratio at h
  rw [c,b,← div_mul_eq_div_div] at h
  push_cast at h
  rw [Rec.answer12,show (12:ℝ)*Rec.cumulative (3*m)+4 = (6*Rec.cumulative (3*m)+2)*2 by ring]
  exact h

theorem lowerFrom
    (pack : ∀ k, 8 ≤ k → Even k → PackAll k)
    (h₃ : ∀ k, 8 ≤ k → Even k → ¬ 3 ∣ k → Lift k 3)
    (h₄ : ∀ k, 8 ≤ k → Even k → k % 12 = 6 → Lift k 4) :
    ∀ k, 8 ≤ k → Even k → Lower k (answer k) := by
  intro k hk ev
  have p := pack k hk ev
  by_cases nd : ¬ 3 ∣ k
  · have h := liftLower (by omega) nd p (h₃ k hk ev nd) (sound three.1 (by rw [three.2.1];decide))
    norm_num [answer,nd,ratio,three.2.1,three.2.2] at h ⊢
    exact h
  by_cases y : k % 12 = 6
  · have h := liftLower (by omega) (by omega) p (h₄ k hk ev y) (sound four.1 (by rw [four.2.1];decide))
    norm_num [answer,nd,y,ratio,four.2.1,four.2.2] at h ⊢
    exact h
  obtain ⟨j,e⟩ := ev
  exact exactLower hk (by omega) p


theorem sufficient
    (pack : ∀ k, 8 ≤ k → Even k → PackAll k)
    (h₃ : ∀ k, 8 ≤ k → Even k → ¬ 3 ∣ k → Lift k 3)
    (h₄ : ∀ k, 8 ≤ k → Even k → k % 12 = 6 → Lift k 4) : Theorem11 :=
  equivalence.mpr (lowerFrom pack h₃ h₄)

end
end BES.Construct
end
