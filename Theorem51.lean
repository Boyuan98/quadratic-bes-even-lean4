module
public import LinkCount
public import Charge
@[expose] public section
namespace BES
open Finset Growth TypeA Block
open scoped Classical
variable {α : Type} [DecidableEq α] {G : Fam α} {k : ℕ}

theorem theorem51 (a : Adm k G) (hk : 8 ≤ k) (ev : Even k) :
    8*G.card + ((pairs G (k/2)) \ pairs G 2).card ≤ 3*(pairs G (k/2)).card := by
  obtain ⟨C,h,cost⟩ := Charge.cost a (by omega)
  let A := C.filter (Qualifies G)
  let B := C.filter fun K => ¬ Qualifies G K
  have ha : ∀ K ∈ A, Qualifies G K := fun _ m => (mem_filter.mp m).2
  have hb : ∀ K ∈ B, TypeBLink G K := fun K m =>
    ⟨h K (mem_filter.mp m).1,(mem_filter.mp m).2⟩
  obtain ⟨_,_,_,_,d,_⟩ := lemma57 a hk ev B hb
  have c : A.card + B.card = C.card := card_filter_add_card_filter_not (Qualifies G)
  exact LinkCount.fromLinks a hk ev ha d (by omega)

theorem finite51 (hk : 8 ≤ k) (ev : Even k) {n : ℕ} {H : Fam (Fin n)} (a : Adm k H) :
    8*H.card ≤ 3*n.choose 2 := by
  have sub : pairs H (k/2) ⊆ (univ : Finset (Fin n)).powersetCard 2 := by
    intro p m
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp (mem_filter.mp m).1).2⟩
  have b := card_le_card sub
  rw [card_powersetCard,card_univ,Fintype.card_fin] at b
  have := theorem51 a hk ev
  omega

theorem upper51 (hk : 8 ≤ k) (ev : Even k) :
    Filter.limsup (admDensity k) Filter.atTop ≤ (3:ℝ)/16 := by
  rw [show (3:ℝ)/16 = 1/(2*(8/3)) by norm_num]
  apply finiteUpper (by norm_num)
  intro n H a
  have b : 8*(H.card:ℝ) ≤ 3*(n.choose 2:ℝ) := by exact_mod_cast finite51 hk ev a
  linarith
#print axioms theorem51
#print axioms finite51
#print axioms upper51
end BES
end
