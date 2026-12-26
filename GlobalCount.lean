module
public import Lemma52
public import Statement
@[expose] public section
open Finset
open scoped Classical
namespace BES.GlobalCount
variable {β γ : Type}
noncomputable def deg (r : β → γ → Prop) (P : Finset γ) (i : β) :=
  (P.filter (r i)).card

lemma transpose (r : β → γ → Prop) (I : Finset β) (P : Finset γ) :
    ∑ i ∈ I, deg r P i = ∑ p ∈ P, deg (flip r) I p := by
  simp only [deg,card_eq_sum_ones,sum_filter,flip]
  exact sum_comm

-- Eliminate leaves on either side. This counts incidences even for multiple
-- branches sharing a common tip.
theorem peel (r : β → γ → Prop) (I : Finset β) (P : Finset γ)
    (noCore : ∀ A ⊆ I, ∀ Q ⊆ P, Q.Nonempty →
      (∀ i ∈ A, 2 ≤ deg r Q i) → (∀ q ∈ Q, 2 ≤ deg (flip r) A q) → False)
    (pos : 0 < I.card + P.card) :
    (∑ i ∈ I, deg r P i) + 1 ≤ I.card + P.card := by
  classical
  rcases I.eq_empty_or_nonempty with rfl|ni
  · simpa using pos
  rcases P.eq_empty_or_nonempty with rfl|np
  · simp [deg]; exact ni
  by_cases low : ∃ i ∈ I, deg r P i ≤ 1
  · obtain ⟨i,h,u⟩ := low
    have m := card_pos.mpr np
    have f := peel r (I.erase i) P (fun A s => noCore A (s.trans (erase_subset _ _))) (by omega)
    rw [← add_sum_erase I (deg r P) h]
    rw [card_erase_of_mem h] at f
    have := card_pos.mpr ni
    omega
  push Not at low
  have right : ∃ p ∈ P, deg (flip r) I p ≤ 1 := by
    by_contra! b
    exact noCore I Subset.rfl P Subset.rfl np low b
  obtain ⟨p,h,u⟩ := right
  have m := card_pos.mpr ni
  have f := peel r I (P.erase p)
    (fun A s Q v => noCore A s Q (v.trans (erase_subset _ _))) (by omega)
  rw [transpose,← add_sum_erase P (deg (flip r) I) h]
  rw [transpose,card_erase_of_mem h] at f
  have := card_pos.mpr np
  omega
termination_by I.card + P.card
decreasing_by
  · have := card_pos.mpr ni; rw [card_erase_of_mem h];omega
  · have := card_pos.mpr np; rw [card_erase_of_mem h];omega

open Block Incidence
variable {α : Type} [DecidableEq α] {G : Fam α} {k : ℕ}

noncomputable def branches (G : Fam α) := G.powerset.filter (Component G)
lemma branchMem {B : Fam α} : B ∈ branches G ↔ Component G B :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.sub,h⟩⟩

lemma high {r : β → γ → Prop} {i : β} {P : Finset γ} (h : 2 ≤ deg r P i) :
    ∃ p q, p ≠ q ∧ p ∈ P ∧ q ∈ P ∧ r i p ∧ r i q := by
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp h
  exact ⟨p,q,ne,(mem_filter.mp hp).1,(mem_filter.mp hq).1,(mem_filter.mp hp).2,
    (mem_filter.mp hq).2⟩

theorem incidences (a : Adm k G) (hk : 2 ≤ k) (I : Finset (Fam α))
    (sub : I ⊆ branches G) (P : Fam α) (covers : ∀ B ∈ I, near B ⊆ P)
    (ne : I.Nonempty) :
    (∑ B ∈ I, (near B).card) + 1 ≤ I.card + P.card := by
  let r := fun B (p : Finset α) => p ∈ near B
  have eq : ∀ B ∈ I, (near B).card = deg r P B := by
    intro B h
    have t : @Finset.filter _ (r B) (fun x => Classical.propDecidable (r B x)) P = near B := by
      ext p
      rw [@Finset.mem_filter _ (r B) (fun x => Classical.propDecidable (r B x))]
      exact ⟨And.right,fun x => ⟨covers B h x,x⟩⟩
    exact congrArg card t.symm
  rw [sum_congr rfl eq]
  apply peel r I P _ (by have := card_pos.mpr ne;omega)
  intro A u Q _ nq l y
  have c : Core G (fun B => B ∈ A) (fun p => p ∈ Q) :=
    ⟨nq,fun B h => ⟨branchMem.mp (sub (u h)),high (l B h)⟩,fun p h => high (y p h)⟩
  obtain ⟨F,v,e,b,_⟩ := extractK a hk c
  have t := (a.2 F v (card_pos.mp (by omega)) e.le).2 e
  omega

theorem global (a : Adm k G) (hk : 2 ≤ k) (ne : G.Nonempty) :
    (shadow G).card = 2*G.card + (branches G).card ∧
    3*G.card + 1 ≤ (branches G).card + (near G).card := by
  have union : (branches G).biUnion id = G := by
    apply Subset.antisymm (biUnion_subset.mpr (fun B h => (branchMem.mp h).sub))
    intro e h
    obtain ⟨B,b,m⟩ := componentExists a h
    exact mem_biUnion.mpr ⟨B,branchMem.mpr b,m⟩
  have edges : G.card = ∑ B ∈ branches G, B.card := by
    have l : (branches G : Set (Fam α)).PairwiseDisjoint id := fun _ h _ t n =>
      apart a (branchMem.mp h) (branchMem.mp t) n
    exact (congrArg card union.symm).trans (card_biUnion l)
  have su : (branches G).biUnion shadow = shadow G := by
    apply Subset.antisymm (biUnion_subset.mpr (fun B h => shadowMono (branchMem.mp h).sub))
    intro p h
    obtain ⟨c,e,he,v⟩ := sh.mp h
    obtain ⟨B,b,m⟩ := componentExists a he
    exact mem_biUnion.mpr ⟨B,branchMem.mpr b,sh.mpr ⟨c,e,m,v⟩⟩
  have sd : (branches G : Set (Fam α)).PairwiseDisjoint shadow := by
    intro B h D t n
    exact disjoint_left.mpr fun _ x y => n (unique (branchMem.mp h) (branchMem.mp t) x y)
  have count : ∀ B ∈ branches G, (shadow B).card = 2*B.card+1 ∧ 3*B.card ≤ (near B).card := by
    intro B h
    have b := branchMem.mp h
    exact (branchCount a b.conn b.sub (small a b hk).1.le).2
  constructor
  · calc
      _ = ∑ B ∈ branches G, (shadow B).card :=
        (congrArg card su.symm).trans (card_biUnion sd)
      _ = ∑ B ∈ branches G, (2*B.card+1) := sum_congr rfl fun B h => (count B h).1
      _ = _ := by rw [sum_add_distrib,← mul_sum,← edges]; simp
  · obtain ⟨e,h⟩ := ne
    obtain ⟨B,b,_⟩ := componentExists a h
    have m := incidences a hk (branches G) Subset.rfl (near G)
      (fun D v => nearMono (branchMem.mp v).sub) ⟨B,branchMem.mpr b⟩
    have l : ∑ D ∈ branches G, 3*D.card ≤ ∑ D ∈ branches G, (near D).card :=
      sum_le_sum fun D v => (count D v).2
    rw [← mul_sum,← edges] at l
    omega


theorem finite (a : Adm k G) (hk : 2 ≤ k) (ne : G.Nonempty) :
    5*G.card + 1 ≤ 2*(near G).card := by
  obtain ⟨x,y⟩ := global a hk ne
  have h := card_le_card (shNear a.1)
  omega

theorem densityBound (hk : 2 ≤ k) :
    Filter.limsup (admDensity k) Filter.atTop ≤ (1:ℝ)/5 := by
  rw [show (1:ℝ)/5 = 1/(2*(5/2)) by norm_num]
  apply finiteUpper (by norm_num)
  intro n H a
  have b : near H ⊆ (V H).powersetCard 2 := filter_subset _ _
  have l := card_le_card b
  rw [card_powersetCard] at l
  have v := card_le_card (subset_univ (V H))
  rw [card_univ,Fintype.card_fin] at v
  have u := l.trans (Nat.choose_le_choose 2 v)
  have t : 5*H.card ≤ 2*n.choose 2 := by
    rcases H.eq_empty_or_nonempty with rfl|ne
    · simp
    have z := finite a hk ne
    omega
  have x : 5*(H.card:ℝ) ≤ 2*(n.choose 2:ℝ) := by exact_mod_cast t
  linarith
#print axioms peel
#print axioms incidences
#print axioms global
#print axioms finite
#print axioms densityBound
end BES.GlobalCount
end
