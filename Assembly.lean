module
public import Asymptotic
public import BuildExact
public import Twelve
public import TypeA
public import External
public import Theorem51
public import Theorem62
public import Theorem81
public import ElevenFinal
@[expose] public section
open Filter Finset Topology
namespace BES.Assembly
open Seeds
-- Construct.mainInputs in PackReduction.lean discharges the explicit interfaces of this file.
def Universal (k : ℕ) : Prop :=
  ∀ n (H : Fam (Fin n)), Adm k H →
    8*H.card + ((pairs H (k/2)) \ pairs H 2).card ≤ 3*(pairs H (k/2)).card

def Six (k : ℕ) : Prop :=
  ∀ n (H : Fam (Fin n)), Adm k H → 11*H.card ≤ 4*n.choose 2

def TwelveUpper : Prop :=
  ∀ n (H : Fam (Fin n)), Adm 12 H → 92*H.card ≤ 31*n.choose 2

def ExactConstruction (k : ℕ) : Prop :=
  ∃ F L : System, Adm k F ∧ F.card = 2*D k+1 ∧ L.card = 6*D k+2 ∧ pairs F (k/2) ⊆ L

noncomputable def rate (k : ℕ) : ℝ := 3 - 1/(2*(D k:ℝ)+1)

def ResidualUpper (k : ℕ) : Prop :=
  ∀ n (H : Fam (Fin n)), Adm k H → rate k * H.card ≤ ((pairs H k).card : ℝ)

structure Inputs : Prop where
  reduction : ∀ k, 8 ≤ k → Even k → Reduction k
  packing : ∀ k, 8 ≤ k → Even k → Packing k
  lift3 : ∀ k, 8 ≤ k → Even k → ¬ 3 ∣ k → Lift k 3
  lift4 : ∀ k, 8 ≤ k → Even k → k % 12 = 6 → Lift k 4

theorem construction (k : ℕ) (hk : 24 ≤ k) (d : 12 ∣ k) : ExactConstruction k := by
  obtain ⟨m,rfl⟩ := d
  have ev : Even (12*m) := ⟨6*m,by omega⟩
  have z := Construct.construct (n:=3*m) (by omega) ev (by omega)
  unfold ExactConstruction
  rw [show D (12*m) = Rec.cumulative (3*m) by unfold D Rec.cumulative; rw [show 12*m/4 = 3*m by omega]]
  exact ⟨_,_,z⟩


theorem residual {k : ℕ} (hk : 24 ≤ k) (d : 12 ∣ k) : ResidualUpper k := by
  obtain ⟨m,rfl⟩ := d
  have hm : 2 ≤ m := by omega
  intro n H a
  exact Nine.finite94 hm (Ten.Model.coeffBounds m).1 (Ten.Model.coeffBounds m).2 (Ten.light hm) a


theorem universal {k : ℕ} (hk : 8 ≤ k) (ev : Even k) : Universal k :=
  fun _ _ a => theorem51 a hk ev

theorem pairCount {n : ℕ} (H : Fam (Fin n)) (r : ℕ) :
    (pairs H r).card ≤ n.choose 2 := by
  classical
  have u : pairs H r ⊆ (V H).powersetCard 2 := filter_subset _ _
  have b := card_le_card (subset_univ (V H))
  rw [card_univ,Fintype.card_fin] at b
  apply (card_le_card u).trans
  rw [card_powersetCard]
  exact Nat.choose_le_choose _ b

theorem first {k : ℕ} (red : Reduction k) (pack : Packing k) (lift : Lift k 3)
    (ev : Even k) (hk : 8 ≤ k) (nd : ¬ 3 ∣ k) :
    Tendsto (density k) atTop (𝓝 (3/16)) := by
  apply combine red (lower3 (by omega) nd pack lift)
  exact upper51 hk ev

theorem six {k : ℕ} (hk : 12 ≤ k) (d : 6 ∣ k) : Six k :=
  fun _ _ a => BES.Six.finite62 hk d a

theorem second {k : ℕ} (red : Reduction k) (pack : Packing k) (lift : Lift k 4)
    (hk : 8 ≤ k) (m : k % 12 = 6) :
    Tendsto (density k) atTop (𝓝 (2/11)) := by
  apply combine red (lower4 (by omega) (by omega) pack lift)
  exact BES.Six.upper62 (by omega) (by omega)

theorem twelve : TwelveUpper := fun _ _ a => BES.Eight.finite81 a

theorem at12 (red : Reduction 12) (pack : Packing 12) :
    Tendsto (density 12) atTop (𝓝 (answer 12)) := by
  have eq : D 12 = 15 := by decide +kernel
  have val : answer 12 = 31/184 := by norm_num [answer,eq]
  rw [val]
  apply combine red (Twelve.lower12 pack)
  rw [show (31:ℝ)/184 = 1/(2*(92/31)) by norm_num]
  apply finiteUpper (by norm_num)
  intro n G a
  have c : 92*(G.card:ℝ) ≤ 31*(n.choose 2:ℝ) := by exact_mod_cast twelve n G a
  linarith

theorem third {k : ℕ} (red : Reduction k) (pack : Packing k)
    (lower : ExactConstruction k) (hk : 24 ≤ k) (h : 12 ∣ k) :
    Tendsto (density k) atTop (𝓝 (answer k)) := by
  have val : answer k = (2*(D k:ℝ)+1)/(12*(D k:ℝ)+4) := by
    unfold answer; split_ifs <;> first | rfl | omega
  rw [val]
  have nn := Nat.cast_nonneg (α:=ℝ) (D k)
  apply combine red
  · obtain ⟨F,L,a,c,b,sub⟩ := lower
    have ne := card_pos.mp (show 0 < F.card by omega)
    have p : (0:ℝ) < (pairs F (k/2)).card := by exact_mod_cast nonemptyPairs (by omega) a ne
    have l : ((pairs F (k/2)).card:ℝ) ≤ 6*(D k:ℝ)+2 := by
      exact_mod_cast (card_le_card sub).trans b.le
    apply le_trans _ (pack F a ne)
    rw [c]; push_cast
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  · have rp : 0 < rate k := by
      have y : 1/(2*(D k:ℝ)+1) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      unfold rate;linarith
    have eq : (2*(D k:ℝ)+1)/(12*(D k:ℝ)+4) = 1/(2*rate k) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]
      unfold rate
      have z : 2*(D k:ℝ)+1 ≠ 0 := by linarith
      field_simp
      ring
    rw [eq]
    apply finiteUpper rp
    intro n G a
    exact (residual hk h n G a).trans (by exact_mod_cast pairCount G k)

theorem conditional (h : Inputs) : Theorem11 := by
  intro k hk ev
  have red := h.reduction k hk ev
  have pack := h.packing k hk ev
  by_cases nd : ¬ 3 ∣ k
  · rw [show answer k = 3/16 by simp [answer,nd]]
    exact first red pack (h.lift3 k hk ev nd) ev hk nd
  by_cases m : k % 12 = 6
  · rw [show answer k = 2/11 by unfold answer; split_ifs <;> first | rfl | omega]
    exact second red pack (h.lift4 k hk ev m) hk m
  by_cases t : k = 12
  · subst k; exact at12 red pack
  obtain ⟨j,e⟩ := ev
  have z : 24 ≤ k := by omega
  have u : 12 ∣ k := by omega
  exact third red pack (construction k z u) z u
#check conditional
#print axioms conditional
end BES.Assembly
end
