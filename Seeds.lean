module
public import Statement
@[expose] public section
namespace BES.Seeds
open Finset Filter
abbrev System := Fam ℕ
def E3 : System := {{0,1,2},{1,3,4},{2,3,4}}
def J3 : System := {{0,1},{0,2},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}}
def E4 : System := {{0,2,3},{1,2,3},{0,4,5},{1,4,5}}
def J4 : System := {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},{0,4},{0,5},{1,4},{1,5},{4,5}}

def cert (d : ℕ) (E J : System) : Bool :=
  decide (∀ e ∈ E, e.card = 3) &&
  decide (∀ p ∈ J, p.card = 2 ∧ p ⊆ V E) &&
  decide (∀ S ∈ E.powerset, 0 < S.card →
    S.card + 2 ≤ (V S).card ∧ ((V S).card = S.card + 2 →
    (3 ≤ S.card → d ∣ S.card) ∧ (S.card ≤ 2 → (V S).powersetCard 2 ⊆ J)))

set_option maxHeartbeats 5000000 in
theorem three : cert 3 E3 J3 = true ∧ E3.card = 3 ∧ J3.card = 8 := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem four : cert 4 E4 J4 = true ∧ E4.card = 4 ∧ J4.card = 11 := by decide +kernel

structure Valid (k d β : ℕ) (E J : System) : Prop where
  triple : Triple E
  ne : E.Nonempty
  pair : ∀ p ∈ J, p.card = 2 ∧ p ⊆ V E
  sparse : ∀ S ⊆ E, S.Nonempty → S.card ≤ k → S.card + 2 ≤ (V S).card
  divides : ∀ S ⊆ E, Tight S → S.card ≤ k → 3 ≤ S.card → d ∣ S.card
  paid : ∀ S ⊆ E, Tight S → S.card ≤ k → S.card ≤ β → (V S).powersetCard 2 ⊆ J

variable {k d β : ℕ} {E J : System}

theorem sound (c : cert d E J = true) (n : 0 < E.card) : Valid k d 2 E J := by
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at c
  obtain ⟨⟨t,p⟩,h⟩ := c
  exact ⟨t,card_pos.mp n,p,fun S s u _ => (h S (mem_powerset.mpr s) (card_pos.mpr u)).1,
    fun S s u _ => ((h S (mem_powerset.mpr s) (card_pos.mpr u.1)).2 u.2).1,
    fun S s u _ => ((h S (mem_powerset.mpr s) (card_pos.mpr u.1)).2 u.2).2⟩

theorem admissible (hk : 4 ≤ k) (nd : ¬ d ∣ k) (h : Valid k d β E J) : Adm k E := by
  refine ⟨h.triple,fun S s n l => ⟨h.sparse S s n l,?_⟩⟩
  intro eq
  by_contra! bad
  have b := h.sparse S s n l
  exact nd (eq ▸ h.divides S s ⟨n,by omega⟩ l (by omega))

noncomputable def ratio (E J : System) := (E.card : ℝ)/(J.card : ℝ)

-- The lifting interface. Profitable.lean gives an unconditional proof.
def Lift (k d : ℕ) : Prop :=
  ∀ β : ℕ, 2 ≤ β → ∀ E J, Valid k d β E J → ∀ ε : ℝ, 0 < ε →
    ∃ F L, Valid k d (2*β+1) F L ∧ ratio E J - ε ≤ ratio F L

theorem iterate (lift : Lift k d) (h : Valid k d 2 E J)
    (n : ℕ) (ε : ℝ) (pos : 0 < ε) :
    ∃ b F L, n+2 ≤ b ∧ Valid k d b F L ∧ ratio E J - ε ≤ ratio F L := by
  induction n generalizing ε with
  | zero => exact ⟨2,E,J,by omega,h,by linarith⟩
  | succ n ih =>
    obtain ⟨b,F,L,lo,v,w⟩ := ih (ε/2) (by linarith)
    obtain ⟨A,B,u,r⟩ := lift b (by omega) F L v (ε/2) (by linarith)
    exact ⟨_,A,B,by omega,u,by linarith⟩

theorem nonemptyPairs (hk : 2 ≤ k) (a : Adm k E) (n : E.Nonempty) :
    0 < (pairs E (k/2)).card := by
  classical
  obtain ⟨e,he⟩ := n
  have c := a.1 e he
  obtain ⟨p,s,t⟩ := exists_subset_card_eq (show 2 ≤ e.card by omega)
  exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨s.trans (Block.edgeV he),t⟩,
    1,by omega,t,{e},singleton_subset_iff.mpr he,Block.singleT c,card_singleton _,
    by rwa [Block.singleV]⟩⟩

theorem lower (hk : 4 ≤ k) (nd : ¬ d ∣ k) (pack : Packing k) (lift : Lift k d)
    (h : Valid k d 2 E J) : ratio E J / 2 ≤ limsup (admDensity k) atTop := by
  classical
  by_contra! bad
  let ε := ratio E J / 2 - limsup (admDensity k) atTop
  have ep : 0 < ε := sub_pos.mpr bad
  obtain ⟨b,F,L,bl,v,w⟩ := iterate lift h k ε ep
  have a := admissible hk nd v
  have sub : pairs F (k/2) ⊆ L := by
    intro p hp
    obtain ⟨_,j,l,c,S,s,t,e,u⟩ := mem_filter.mp hp
    exact v.paid S s t (by omega) (by omega) (mem_powersetCard.mpr ⟨u,c⟩)
  have l : ((pairs F (k/2)).card : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast card_le_card sub
  have p : (0 : ℝ) < ((pairs F (k/2)).card : ℝ) := by
    exact_mod_cast nonemptyPairs (by omega) a v.ne
  have r : ratio F L / 2 ≤ limsup (admDensity k) atTop := by
    apply le_trans _ (pack F a v.ne)
    unfold ratio
    rw [← div_mul_eq_div_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)
  dsimp [ε] at w
  linarith

theorem lower3 (hk : 4 ≤ k) (nd : ¬ 3 ∣ k) (pack : Packing k) (lift : Lift k 3) :
    3/16 ≤ limsup (admDensity k) atTop := by
  have h := lower hk nd pack lift (sound three.1 (by rw [three.2.1]; decide))
  norm_num [ratio,three.2.1,three.2.2] at h ⊢
  exact h

theorem lower4 (hk : 4 ≤ k) (nd : ¬ 4 ∣ k) (pack : Packing k) (lift : Lift k 4) :
    2/11 ≤ limsup (admDensity k) atTop := by
  have h := lower hk nd pack lift (sound four.1 (by rw [four.2.1]; decide))
  norm_num [ratio,four.2.1,four.2.2] at h ⊢
  exact h
#print axioms three
#print axioms four
#print axioms iterate
#print axioms lower3
#print axioms lower4
end BES.Seeds
end
