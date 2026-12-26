module
public import GreedyRare
public import GreedyBills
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

def Board.between (H : Board ι r k j) (x f : ι) (Y : Finset ι) :=
  (univ : Finset ι).powerset.filter (fun C =>
    H.Crit C ∧ x ∈ C ∧ f ∈ C.erase x ∧ ¬ rest C x f ⊆ Y)

@[simp] lemma betweenMem : C ∈ H.between x f Y ↔
    H.Crit C ∧ x ∈ C ∧ f ∈ C.erase x ∧ ¬ rest C x f ⊆ Y := by
  simp [Board.between]

def Board.extra (H : Board ι r k j) (X Y : Finset ι) (f : ι) (M : Finset ι) :=
  Y ⊆ M ∧ ∃ x ∈ X, ∃ C ∈ H.between x f Y, rest C x f ⊆ M

lemma clip (c : H.Crit C) (u : x ∈ C) (v : f ∈ C.erase x) (a : ¬ rest C x f ⊆ Y) :
    (H.v C \ H.v (insert f (insert x Y))).card < r*(rest C x f \ Y).card := by
  let A := insert f (insert x Y)
  have t : C \ (C ∩ A) = rest C x f \ Y := by
    ext i
    simp only [mem_sdiff,mem_inter,mem_rest,A,mem_insert]
    tauto
  have w : C ∩ A ⊂ C := by
    refine ⟨inter_subset_left,fun h => a ?_⟩
    intro i m
    obtain ⟨y,z,q⟩ := mem_rest.mp m
    exact (mem_insert.mp ((mem_insert.mp (mem_inter.mp (h q)).2).resolve_left y)).resolve_left z
  have s : ({f,x} : Finset ι) ⊆ C ∩ A := subset_inter
    (insert_subset (mem_of_mem_erase v) (singleton_subset_iff.mpr u))
    (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self _ _))))
  have z := c.grow w ((card_pair (mem_erase.mp v).1).ge.trans (card_le_card s))
  rw [t] at z
  exact lt_of_le_of_lt (card_le_card (sdiff_subset_sdiff Subset.rfl (vMono inter_subset_right))) z

def spill (r k l : ℕ) (T : ℝ) :=
  (l:ℝ)*rareK r k ((l+2)*(r+2))*T^(l+k)

lemma spillNN (r k l : ℕ) {T : ℝ} (h : 0 ≤ T) : 0 ≤ spill r k l T :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (rareKnn _ _ _)) (pow_nonneg h _)

lemma Board.Regular.extra (w : H.Regular n g h) (cap : Cap H n μ T) (z : 1 ≤ T)
    (a : X.card ≤ l) (b : Y.card ≤ l) (f : ι) :
    (base n r)^Y.card * μ.prob (H.extra X Y f) ≤ spill r k l T/n := by
  have hp : 0 < T := by linarith
  have d := basePos w.pos r
  let P := fun x M => Y ⊆ M ∧ ∃ C ∈ H.between x f Y, rest C x f ⊆ M
  have per : ∀ x ∈ X, (base n r)^Y.card * μ.prob (P x) ≤
      rareK r k ((l+2)*(r+2))*T^(l+k)/n := by
    intro x _
    let Q := fun C M => Y ⊆ M ∧ rest C x f ⊆ M
    have y := μ.cover (a₁:=P x) (H.between x f Y) Q (by
      rintro M ⟨u,C,m,v⟩
      exact ⟨C,m,u,v⟩)
    have l' := mul_le_mul_of_nonneg_left y (show 0 ≤ (base n r)^Y.card by positivity)
    rw [mul_sum] at l'
    apply l'.trans
    have hw : (H.v (insert f (insert x Y))).card ≤ (l+2)*(r+2) := by
      apply (vUpper _ _).trans
      have := card_insert_le x Y
      have := card_insert_le f (insert x Y)
      exact Nat.mul_le_mul_right _ (by omega)
    apply w.rare hw (by positivity) (fun C => (rest C x f \ Y).card)
    intro C m
    obtain ⟨c,u,v,g⟩ := betweenMem.mp m
    have o := (card_le_card (sdiff_subset.trans (restSub (x:=x) (f:=f) (C:=C)) :
      rest C x f \ Y ⊆ C)).trans c.high
    exact ⟨o,clip c u v g,cap.events w.pos z (fun _ h => h) (by omega)⟩
  have y := μ.cover (a₁:=H.extra X Y f) X P (by
    rintro M ⟨u,x,m,v⟩;exact ⟨x,m,u,v⟩)
  have o := mul_le_mul_of_nonneg_left y (show 0 ≤ (base n r)^Y.card by positivity)
  rw [mul_sum] at o
  apply (o.trans (sum_le_sum per)).trans
  rw [sum_const,nsmul_eq_mul,spill]
  apply (mul_le_mul_of_nonneg_right (show (X.card:ℝ) ≤ l by exact_mod_cast a)
    (div_nonneg (mul_nonneg (rareKnn _ _ _) (by positivity)) (Nat.cast_nonneg _))).trans
  exact le_of_eq (by ring)

lemma Board.Regular.moveCost (w : H.Regular n g h) (cap : Cap H n μ T) (z : 1 ≤ T)
    (t : H.Test X Y) (a : X.card ≤ l) (b : Y.card ≤ l) (m : f ∈ Y) :
    loss H n μ X (Y.erase f) f ≤ spill r k l T/n := by
  apply le_trans _ (w.extra cap z a ((card_le_card (show Y.erase f ⊆ Y from erase_subset _ _)).trans b) f)
  unfold loss
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (basePos w.pos r).le _)
  apply μ.le
  intro M y
  obtain ⟨w',o⟩ := H.witness y.1 y.2
  cases w' with
  | pair p =>
    obtain ⟨u,v⟩ := o
    obtain ⟨i,j,a⟩ := mem_biUnion.mp u
    exact (disjoint_left.mp (t.free _ j).1 a (paidMem m v)).elim
  | link i C =>
    obtain ⟨u,c,g,v,d⟩ := o
    refine ⟨y.1.1,i,u,C,betweenMem.mpr ⟨c,g,v,?_⟩,d⟩
    intro q
    apply (t.free _ u).2 C c g
    rw [← insert_erase v]
    exact insert_subset m (q.trans (erase_subset _ _))

end
end BES.Greedy
end
