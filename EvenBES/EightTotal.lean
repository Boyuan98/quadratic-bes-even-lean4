module
public import EightBudget
@[expose] public section
namespace BES.Eight
open Seven Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k : ℕ}

variable {I C E : Finset (Fam α)}

def owners (C : Finset (Fam α)) (p : Finset α) := C.filter fun A => p ∈ allP A
lemma owns : A ∈ owners C p ↔ A ∈ C ∧ p ∈ allP A := mem_filter
lemma none (n : ¬ inside C p) : owners C p = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro A m
  exact n ⟨A,owns.mp m⟩
lemma onlyB (f : Frame G M L C E) (y : B ∈ E) (v : p ∈ allP B) : owners E p = {B} := by
  ext D
  rw [owns,mem_singleton]
  exact ⟨fun h => bUnique f h.1 y h.2 v,by rintro rfl;exact ⟨y,v⟩⟩
lemma countA (f : Frame G M L C E) (h : inside C p) :
    2*aCost L C E p + 62*(owners C p).card ≤
      62 + ∑ A ∈ owners C p, aBill L C E A p := by
  obtain ⟨A,x,u⟩ := h
  by_cases g : mate C A p
  · obtain ⟨D,y,n,v⟩ := g
    have eq : owners C p = {A,D} := by
      ext X
      rw [owns,mem_insert,mem_singleton]
      refine ⟨fun ⟨z,w⟩ => ?_,?_⟩
      · by_cases m : A = X
        · exact .inl m.symm
        exact .inr (mateOne f x y z n m u v u w).1.symm
      rintro (rfl|rfl) <;> exact ⟨by assumption,by assumption⟩
    rw [eq,card_pair n,sum_pair n]
    unfold aBill fee
    rw [ite_eq_left (show mate C A p from ⟨D,y,n,v⟩),ite_eq_left (show mate C D p from ⟨A,x,n.symm,u⟩)]
    omega
  have eq : owners C p = {A} := by
    ext D
    rw [owns,mem_singleton]
    refine ⟨fun ⟨y,v⟩ => ?_,by rintro rfl;exact ⟨x,u⟩⟩
    by_contra n
    exact g ⟨D,y,Ne.symm n,v⟩
  rw [eq,card_singleton,sum_singleton,aBill]
  omega

def finalW (L : Fam α) (C E : Finset (Fam α)) (p : Finset α) :=
  if inside C p ∨ inside E p then 31 else Seven.score L (splitPay C E) p
lemma payPair (f : Frame G M L C E) (p : Finset α) :
    2*Seven.score L (splitPay C E) p + 62*(owners C p).card + 62*(owners E p).card ≤
    2*finalW L C E p + (∑ A ∈ owners C p, aBill L C E A p) +
      2*∑ B ∈ owners E p, bCost C L (splitPay C E) B p := by
  by_cases y : inside E p
  · obtain ⟨B,h,v⟩ := y
    rw [onlyB f h v,card_singleton,sum_singleton,bCost,finalW,ite_eq_left
      (show inside C p ∨ inside E p from .inr ⟨B,h,v⟩)]
    by_cases x : inside C p
    · have l := countA f x
      have z : 31 ≤ aCost L C E p + bPay C L B p := by
        have j : p ∈ near B ↔ fast E p := by
          refine ⟨fun u => ⟨B,h,u⟩,?_⟩
          rintro ⟨D,y,m⟩
          rwa [bUnique f h y v (mem_powersetCard.mpr (nv m))]
        simp only [aCost,bPay,x,show inside E p from ⟨B,h,v⟩,ite_true,j]
        split_ifs <;> first | omega | grind
      omega
    rw [none x,card_empty]
    omega
  rw [none y,card_empty]
  by_cases x : inside C p
  · have l := countA f x
    rw [aCost,ite_eq_right y] at l
    simp only [finalW,x,true_or,ite_true]
    omega
  rw [none x,card_empty]
  simp [finalW,x,y]

lemma transposeCost (sub : ∀ A ∈ C, A ⊆ G) (w : Fam α → Finset α → ℕ) :
    (∑ p ∈ allP G, ∑ A ∈ owners C p, w A p) = ∑ A ∈ C, ∑ p ∈ allP A, w A p := by
  unfold owners
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro A h
  rw [← sum_filter,show (allP G).filter (· ∈ allP A) = allP A by
    ext p;exact mem_filter.trans ⟨And.right,fun y => ⟨allMono (sub A h) y,y⟩⟩]
lemma transposeCard (sub : ∀ A ∈ C, A ⊆ G) (h : ∀ A ∈ C, (allP A).card = i) :
    (∑ p ∈ allP G, (owners C p).card) = i*C.card := by
  have l := transposeCost sub (fun _ _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at l
  rw [l,sum_congr rfl h,sum_const,smul_eq_mul,mul_comm]

theorem totalCost (f : Frame G M L C E) : 92*G.card ≤ ∑ p ∈ allP G, finalW L C E p := by
  have u : ∀ A ∈ C, A ⊆ G := fun _ h => (f.aa h).sub
  have v : ∀ B ∈ E, B ⊆ G := fun _ h => (f.six.block _ h).sub
  have z := sum_le_sum (s:=allP G) (fun p _ => payPair f p)
  simp only [sum_add_distrib,← mul_sum] at z
  rw [transposeCard u (i:=15) (fun _ x => (f.aa x).count),
    transposeCard v (i:=28) (fun _ y => (f.six.block _ y).count),
    transposeCost u (aBill L C E),transposeCost v (bCost C L (splitPay C E))] at z
  have l := (lemma71 f.clean (fairPay C E)).trans (sum_le_sum_of_subset (allMono f.ll))
  have a := sum_le_sum (s:=C) fun _ h => aBudget f h
  have b := sum_le_sum (s:=E) fun _ h => bBudget f h (fairPay C E)
  rw [sum_const,smul_eq_mul] at a b
  have i := f.six.count
  have j := f.four.count
  omega

end
end BES.Eight
end
