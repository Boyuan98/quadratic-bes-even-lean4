module
public import GreedyReach
@[expose] public section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}
variable {G : Aim} {ε : ℝ}

def Board.defects (H : Board ι r k j) :=
  (univ : Finset ι).powerset.filter (fun C =>
    2 ≤ C.card ∧ C.card ≤ k ∧ (H.v C).card < r*C.card+2)

@[simp] lemma defectMem : C ∈ H.defects ↔
    2 ≤ C.card ∧ C.card ≤ k ∧ (H.v C).card < r*C.card+2 := by
  simp [Board.defects]

def Board.count (H : Board ι r k j) (M : Finset ι) :=
  ((H.defects.filter (· ⊆ M)).card:ℝ)

def Board.Wide (H : Board ι r k j) (M : Finset ι) :=
  ∀ C ⊆ M, 2 ≤ C.card → C.card ≤ k → r*C.card+2 ≤ (H.v C).card

theorem cleanUp (u : H.Indep M) :
    ∃ S : Finset ι, H.Indep S ∧ H.Wide S ∧ (M.card:ℝ)-H.count M ≤ S.card := by
  let bad := H.defects.filter (· ⊆ M)
  let hit := fun C : Finset ι => if h : C.Nonempty then ({h.choose} : Finset ι) else ∅
  let Z := bad.biUnion hit
  have l : Z.card ≤ bad.card := by
    have y : Z.card ≤ ∑ C ∈ bad, (hit C).card := card_biUnion_le
    have e : ∀ C ∈ bad, (hit C).card ≤ 1 := by
      intro C _
      unfold hit
      split <;> simp
    simpa using y.trans (sum_le_sum e)
  refine ⟨M \ Z,u.down sdiff_subset,?_,?_⟩
  · intro C s a b
    by_contra! p
    have v : C ∈ bad := mem_filter.mpr ⟨defectMem.mpr ⟨a,b,p⟩,s.trans sdiff_subset⟩
    have ne := card_pos.mp (show 0 < C.card by omega)
    have z : ne.choose ∈ Z := mem_biUnion.mpr ⟨C,v,by simp [hit,ne]⟩
    exact (mem_sdiff.mp (s ne.choose_spec)).2 z
  have y := card_sdiff_add_card_inter M Z
  have e := card_le_card (show M ∩ Z ⊆ Z from inter_subset_right)
  rw [sub_le_iff_le_add]
  change (M.card:ℝ) ≤ ((M \ Z).card:ℝ)+(bad.card:ℝ)
  exact_mod_cast (show M.card ≤ (M \ Z).card+bad.card by omega)

def lossCap (r k : ℕ) (T : ℝ) :=
  ((k+1:ℕ):ℝ)*(box r (r*k+1):ℝ)*T^k

lemma probSubset (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (C : Finset ι) :
    mom H n μ ∅ C = (base n r)^C.card * μ.prob (fun M => C ⊆ M) := by
  simp only [mom,Law.prob,Board.Ready,notMem_empty,false_implies,implies_true,and_true]

lemma sumFlags {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    ((S.filter p).card:ℝ) = ∑ i ∈ S, flag (p i) := by
  calc
    _ = ∑ _ ∈ S.filter p, (1:ℝ) := by simp
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases u : p x <;> simp [u]

lemma Board.Regular.defectCost (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T) :
    μ.E H.count ≤ lossCap r k T*n := by
  have dp := basePos w.pos r
  have hp : 0 ≤ T := by linarith
  let f := fun C M : Finset ι => flag (C ⊆ M)
  have y : H.count = fun M => ∑ C ∈ H.defects, f C M := by
    funext M
    exact sumFlags H.defects (· ⊆ M)
  rw [y,μ.sum]
  have v : ∀ C ∈ H.defects, C.card ∈ range (k+1) := by
    intro C m
    exact mem_range.mpr (Nat.lt_succ_of_le (defectMem.mp m).2.1)
  rw [← sum_fiberwise_of_maps_to v]
  have a : ∀ q ∈ range (k+1), (∑ C ∈ H.defects with C.card = q, μ.E (f C)) ≤
      (box r (r*k+1):ℝ)*T^k*n := by
    intro q m
    have qk := Nat.le_of_lt_succ (mem_range.mp m)
    have b := Nat.mul_le_mul_left r qk
    have big := w.large
    let A := H.defects.filter (fun C => C.card = q)
    have c : A.card ≤ n^(r*q+1)*box r (r*k+1) := by
      apply w.count (W:=∅) (by omega) (by rw [card_empty];omega)
      intro C m'
      obtain ⟨a,e⟩ := mem_filter.mp m'
      have z := (defectMem.mp a).2.2
      rw [sdiff_empty]
      rw [e] at z
      omega
    have t : ∀ C ∈ A, μ.E (f C) ≤ T^k / (base n r)^q := by
      intro C m'
      have eq := (mem_filter.mp m').2
      have z := (cap C).trans (pow_le_pow_right₀ tp (eq.le.trans qk))
      rw [probSubset,eq,mul_comm] at z
      exact (le_div_iff₀ (by positivity : 0 < (base n r)^q)).mpr z
    have est := sum_le_sum t
    rw [sum_const,nsmul_eq_mul] at est
    apply est.trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have u : (A.card:ℝ) ≤ (n:ℝ)^(r*q+1)*box r (r*k+1) := by exact_mod_cast c
    apply (mul_le_mul_of_nonneg_right u (pow_nonneg hp k)).trans
    rw [base,← pow_mul,pow_succ]
    exact le_of_eq (by ring)
  apply (sum_le_sum a).trans
  rw [sum_const,card_range,nsmul_eq_mul,lossCap]
  exact le_of_eq (by ring)

end
end BES.Greedy
end
