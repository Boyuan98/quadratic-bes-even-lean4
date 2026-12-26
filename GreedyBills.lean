module
public import GreedyFlow
public import GreedyHit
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

def rows (k : ℕ) := Icc 3 k
@[simp] lemma inRows : q ∈ rows k ↔ 3 ≤ q ∧ q ≤ k := mem_Icc

lemma account (H : Board ι r k j) (X Y : Finset ι) (f : ι) (M : Finset ι) :
    flag (H.leave X Y f M) =
      (∑ p ∈ H.paid X, flag (H.ticket X Y f (.pair p) M)) +
      ∑ x ∈ X, ∑ q ∈ rows k, ∑ C ∈ H.atCrit x q, flag (H.ticket X Y f (.link x C) M) := by
  by_cases l : H.leave X Y f M
  · have u := H.invoiced l
    cases e : H.bill X f M with
    | pair p =>
      rw [e] at u
      obtain ⟨a,b⟩ := u
      simp [Board.ticket,l,e,flag,a]
    | link i C =>
      rw [e] at u
      obtain ⟨m,c,v,t,_⟩ := u
      have r : C.card ∈ rows k := inRows.mpr ⟨c.low,c.high⟩
      have g : C ∈ H.atCrit i C.card := atCritMem.mpr ⟨c,v,rfl⟩
      rw [sum_eq_zero (s:=H.paid X) (fun p _ => offFlag (by
            intro a; have := e.symm.trans a.2; contradiction)),zero_add,
          sum_eq_single_of_mem i m, sum_eq_single_of_mem C.card r, sum_eq_single_of_mem C g]
      · rw [onFlag l,onFlag (show H.ticket X Y f (.link i C) M from ⟨l,e⟩)]
      · intro D _ ne
        apply offFlag
        intro h
        exact ne (Tag.link.inj (h.2.symm.trans e)).2
      · intro b _ nb
        apply sum_eq_zero
        intro D m'
        apply offFlag
        intro h
        have y := (Tag.link.inj (h.2.symm.trans e)).2
        subst D
        exact nb (atCritMem.mp m').2.2.symm
      intro a _ na
      apply sum_eq_zero
      intro q _
      apply sum_eq_zero
      intro D _
      apply offFlag
      intro h
      exact na (Tag.link.inj (h.2.symm.trans e)).1
  simp [Board.ticket,l,flag]

lemma feesAt (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) (f : ι) :
    loss H n μ X Y f =
      (∑ p ∈ H.paid X, fee H n μ X Y f (.pair p)) +
      ∑ x ∈ X, ∑ q ∈ rows k, ∑ C ∈ H.atCrit x q, fee H n μ X Y f (.link x C) := by
  unfold loss fee Law.prob
  simp_rw [account H X Y f]
  rw [μ.add,mul_add]
  congr 1
  · rw [μ.sum _ (fun p M => flag (H.ticket X Y f (.pair p) M)),mul_sum]
  rw [μ.sum _ (fun x M => ∑ q ∈ rows k, ∑ C ∈ H.atCrit x q, flag (H.ticket X Y f (.link x C) M)),mul_sum]
  apply sum_congr rfl
  intro i _
  rw [μ.sum _ (fun q M => ∑ C ∈ H.atCrit i q, flag (H.ticket X Y f (.link i C) M)),mul_sum]
  apply sum_congr rfl
  intro q _
  rw [μ.sum _ (fun C M => flag (H.ticket X Y f (.link i C) M)),mul_sum]

def pairRow (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) (p : Finset ℕ) :=
  (∑ f ∈ H.atPair p, fee H n μ X Y f (.pair p)) / base n r
def linkRow (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) (x : ι) (q : ℕ) :=
  (∑ C ∈ H.atCrit x q, ∑ f ∈ C.erase x, fee H n μ X Y f (.link x C)) / base n r

lemma sumQuot {α : Type} (S : Finset α) (f : α → ℝ) (a : ℝ) :
    (∑ i ∈ S, f i)/a = ∑ i ∈ S, f i/a := by
  simp only [div_eq_mul_inv,sum_mul]

lemma bills (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) :
    drain H n μ X Y = (∑ p ∈ H.paid X, pairRow H n μ X Y p) +
      ∑ x ∈ X, ∑ q ∈ rows k, linkRow H n μ X Y x q := by
  unfold drain pairRow linkRow
  simp_rw [feesAt]
  rw [sum_add_distrib,add_div]
  congr 1
  · rw [sum_comm,← sumQuot]
    congr 1
    apply sum_congr rfl
    intro p _
    symm
    apply sum_subset (subset_univ _)
    intro f _ nf
    apply feeZero
    intro M u
    exact nf (atPairMem.mpr u.2)
  rw [sum_comm,sumQuot]
  apply sum_congr rfl
  intro x _
  rw [sum_comm,sumQuot]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro C _
  symm
  apply sum_subset (subset_univ _)
  intro i _ ni
  apply feeZero
  intro M u
  exact ni u.2.2.2.1

end
end BES.Greedy
end
