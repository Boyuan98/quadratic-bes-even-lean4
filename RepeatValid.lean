module
public import RepeatTight
@[expose] public section
namespace BES.Construct
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {I J : Finset α} {X : α → Finset ℕ} {B : α → Fam ℕ} {i : α}
open Seeds
variable {E L A : α → System} {k d β : ℕ} {S : System}

lemma Batch.validWith (b : Batch k d β I E L) (hk : 2 ≤ k) (hb : 2 ≤ β ∨ d = 1) (ne : I.Nonempty) :
    Valid k d (2*β+1) (I.biUnion E) (I.biUnion (shadowAll E)) := by
  constructor
  · intro e h
    obtain ⟨i,m,x⟩ := mem_biUnion.mp h
    exact (b.seed i m).triple _ x
  · obtain ⟨i,h⟩ := ne
    obtain ⟨e,m⟩ := (b.seed i h).ne
    exact ⟨e,mem_biUnion.mpr ⟨i,h,m⟩⟩
  · intro p m
    obtain ⟨i,h,y⟩ := mem_biUnion.mp m
    obtain ⟨s,c⟩ := mem_powersetCard.mp y
    have t : E i ⊆ I.biUnion E := fun _ z => mem_biUnion.mpr ⟨i,h,z⟩
    exact ⟨c,s.trans (monoV t)⟩
  · exact fun _ s n l => (b.analyzeWith hk hb s n l).1
  · exact fun _ s t l => ((b.analyzeWith hk hb s t.1 l).2 t).1
  exact fun _ s t l => ((b.analyzeWith hk hb s t.1 l).2 t).2

lemma Batch.valid (b : Batch k d β I E L) (hk : 2 ≤ k) (hb : 2 ≤ β) (ne : I.Nonempty) :
    Valid k d (2*β+1) (I.biUnion E) (I.biUnion (shadowAll E)) :=
  b.validWith hk (.inl hb) ne

lemma Batch.cost (b : Batch k d β I E L) (hk : 2 ≤ k) {e j : ℕ}
    (c : ∀ i ∈ I, (E i).card = e) (q : ∀ i ∈ I, (L i).card = j) :
    (I.biUnion E).card = I.card*e ∧
    (I.biUnion (shadowAll E)).card ≤ I.card*j + (I.biUnion (unpaid E L)).card := by
  constructor
  · rw [card_biUnion (b.sep hk),sum_congr rfl c,sum_const,smul_eq_mul]
  have sub : I.biUnion (shadowAll E) ⊆ I.biUnion L ∪ I.biUnion (unpaid E L) := by
    intro p m
    obtain ⟨i,h,x⟩ := mem_biUnion.mp m
    by_cases v : p ∈ L i
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,h,v⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,h,mem_sdiff.mpr ⟨x,v⟩⟩)
  have z : (I.biUnion L).card ≤ ∑ i ∈ I, (L i).card := card_biUnion_le
  rw [sum_congr rfl q,sum_const,smul_eq_mul] at z
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right z _))

lemma paidPosOne {F P : System} (v : Valid k d β F P) (hk : 2 ≤ k) (hb : 1 ≤ β) :
    0 < P.card := by
  obtain ⟨e,h⟩ := v.ne
  have c := v.triple _ h
  obtain ⟨p,s,t⟩ := exists_subset_card_eq (show 2 ≤ e.card by omega)
  exact card_pos.mpr ⟨p,v.paid {e} (singleton_subset_iff.mpr h) (Block.singleT c)
    (by rw [card_singleton];omega) (by rw [card_singleton];omega)
    (mem_powersetCard.mpr ⟨by rwa [Block.singleV],t⟩)⟩

lemma paidPos {F P : System} (v : Valid k d β F P) (hk : 2 ≤ k) (hb : 2 ≤ β) :
    0 < P.card := paidPosOne v hk (by omega)

lemma compareRate {e j m x y ε : ℝ} (p : 0 < ε) (u : 0 < e) (v : 1 ≤ j)
    (_w : 0 < m) (z : 0 < y) (a : x = m*e) (c : y ≤ m*j + (ε/e)*m) :
    e/j-ε ≤ x/y := by
  have jp : 0 < j := by linarith
  have dp : 0 < ε/e := div_pos p u
  have g : 1 ≤ j*(j+ε/e) := one_le_mul_of_one_le_of_one_le v (by linarith)
  have h := mul_le_mul_of_nonneg_left g p.le
  have e1 : e*(ε/e) = ε := by field_simp
  have q : e/j-ε ≤ e/(j+ε/e) := by
    rw [sub_le_comm,div_sub_div _ _ jp.ne' (by positivity : j+ε/e ≠ 0),
      div_le_iff₀ (by positivity)]
    linarith
  apply q.trans
  rw [a,div_le_div_iff₀ (by positivity) z]
  linarith [mul_le_mul_of_nonneg_left c u.le]

end
end BES.Construct
end
