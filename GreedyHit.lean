module
public import GreedyStep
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

inductive Tag (ι : Type)
  | pair (p : Finset ℕ)
  | link (i : ι) (C : Finset ι)

def Board.offers (H : Board ι r k j) (X : Finset ι) (f : ι) (M : Finset ι) : Tag ι → Prop
  | .pair p => p ∈ H.paid X ∧ p ∈ H.pay f
  | .link i C => i ∈ X ∧ H.Crit C ∧ i ∈ C ∧ f ∈ C.erase i ∧ rest C i f ⊆ M

def Board.bill (H : Board ι r k j) (X : Finset ι) (f : ι) (M : Finset ι) : Tag ι :=
  if h : ∃ z, H.offers X f M z then h.choose else .pair ∅

lemma Board.chosen {z : Tag ι} (a : H.offers X f M z)
    (u : ∀ y, H.offers X f M y → y = z) : H.bill X f M = z := by
  have h : ∃ z, H.offers X f M z := ⟨_,a⟩
  rw [Board.bill,dite_eq_left h]
  exact u _ h.choose_spec

lemma Board.killOf {z : Tag ι} (o : H.offers X f M z) : H.kill X f M := by
  intro a
  cases z with
  | pair p =>
    obtain ⟨b,c⟩ := o
    obtain ⟨i,m,u⟩ := mem_biUnion.mp b
    exact disjoint_left.mp (a _ m).1 u (paidMem (mem_insert_self _ _) c)
  | link i C =>
    obtain ⟨m,h,v,w,u⟩ := o
    apply (a _ m).2 C h v
    rw [← insert_erase w]
    exact insert_subset_insert _ u

lemma Board.witness (a : H.Ready (insert f X) Y M) (e : H.kill X f M) :
    ∃ z, H.offers X f M z := by
  by_contra no
  apply e
  intro i m
  have z := a.2 i (mem_insert_of_mem m)
  refine ⟨?_,?_⟩
  · rw [paidIns]
    exact disjoint_union_right.mpr ⟨disjoint_left.mpr
      (fun p b c => no ⟨.pair p,paidMem m b,c⟩),z.1⟩
  intro C h v u
  by_cases g : f ∈ C.erase i
  · apply no
    refine ⟨.link i C,m,h,v,g,?_⟩
    intro j y
    exact (mem_insert.mp (u (mem_of_mem_erase y))).resolve_left (mem_erase.mp y).1
  exact z.2 C h v (fun j y => (mem_insert.mp (u y)).resolve_left (fun q => g (q ▸ y)))

lemma Board.invoiced (a : H.leave X Y f M) : H.offers X f M (H.bill X f M) := by
  have h := H.witness a.1 a.2
  rw [Board.bill,dite_eq_left h]
  exact h.choose_spec

def Board.ticket (H : Board ι r k j) (X Y : Finset ι) (f : ι) (z : Tag ι) (M : Finset ι) :=
  H.leave X Y f M ∧ H.bill X f M = z

def fee (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) (f : ι) (z : Tag ι) :=
  (base n r)^Y.card * μ.prob (H.ticket X Y f z)

lemma feeNN (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι))
    (X Y : Finset ι) (f : ι) (z : Tag ι) : 0 ≤ fee H n μ X Y f z :=
  mul_nonneg (pow_nonneg (by unfold base; positivity) _) (μ.nonneg _)

lemma offered {z : Tag ι} (h : H.ticket X Y f z M) : H.offers X f M z := by
  rw [← h.2]
  exact H.invoiced h.1

lemma feeZero {z : Tag ι} (l : ∀ M, ¬ H.offers X f M z) (Y : Finset ι) (n : ℕ) (μ : Law (Finset ι)) :
    fee H n μ X Y f z = 0 := by
  rw [fee,μ.zero (fun M v => l M (offered v)),mul_zero]

end
end BES.Greedy
end
