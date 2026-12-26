module
public import EightRate
@[expose] public section
namespace BES.Eight
open Seven Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k : ℕ}

variable {I C E : Finset (Fam α)}

omit [DecidableEq α] in
lemma cntAdd {u v w : Finset α → Prop} (h : ∀ p, w p ↔ u p ∨ v p)
    (d : ∀ p, u p → v p → False) : cnt P u + cnt P v = cnt P w := by
  have eq : P.filter w = P.filter u ∪ P.filter v := by
    ext p
    simp only [mem_union,mem_filter,h,and_or_left]
  have dis : Disjoint (P.filter u) (P.filter v) :=
    disjoint_left.mpr fun p m n => d p (mem_filter.mp m).2 (mem_filter.mp n).2
  unfold cnt
  rw [eq,card_union_of_disjoint dis]
omit [DecidableEq α] in
lemma cntZero {u : Finset α → Prop} (h : ∀ p ∈ P, u p → False) : cnt P u = 0 := by
  by_contra! bad
  obtain ⟨p,m,n⟩ := cntPos (Nat.pos_of_ne_zero bad)
  exact h p m n

lemma aMulti (f : Frame G M L C E) (x : A ∈ C) (l : 2 ≤ cnt (allP A) (active L E)) :
    2 * (∑ p ∈ allP A, aCost L C E p) + 31 * cnt (allP A) (mate C A) ≤ 194 := by
  have z := slots f x
  have t := multiToken f x l
  have k := oneMate f x
  have size : (allP A).card = 15 := (f.aa x).count
  by_cases h : 0 < cnt (allP A) (mate C A)
  · obtain ⟨q,u,v⟩ := cntPos (show 0 < cnt (allP A) (active L E) by omega)
    have y := quietMate f x u v h
    have b := sum_le_sum (s:=allP A) fun p m => eachMulti f x l m le_rfl (fun e => (y p m e).elim)
    simp only [sum_add_distrib,sumFee,sum_const,smul_eq_mul,size] at b
    omega
  have b := sum_le_sum (s:=allP A) fun p m => eachMulti f x l m (j:=30) (by decide) (fun _ => le_rfl)
  simp only [sum_add_distrib,sumFee,sum_const,smul_eq_mul,size] at b
  omega

lemma aSmall (f : Frame G M L C E) (x : A ∈ C) (l : cnt (allP A) (active L E) ≤ 1) :
    2 * (∑ p ∈ allP A, aCost L C E p) + 31 * cnt (allP A) (mate C A) ≤ 194 := by
  have z := slots f x
  have k := oneMate f x
  have s := oneSingle f x
  have size : (allP A).card = 15 := (f.aa x).count
  have u : cnt (allP A) (used L C E) ≤ cnt (allP A) (active L E) := cntMono fun _ _ m => m.1
  have xy : cnt (allP A) (part C E) + cnt (allP A) (full C E) = cnt (allP A) (hitB C E) :=
    cntAdd (by intro p;unfold part full;tauto) (fun _ h g => h.2 g.2)
  have all : cnt (allP A) (hitB C E) + cnt (allP A) (used L C E) = cnt (allP A) (slot L C E) :=
    cntAdd (fun _ => Iff.rfl) (fun _ h g => g.1.1 h.1)
  have quiet : Quiet A L E → cnt (allP A) (single L E) = 0 ∧
      (2 ≤ cnt (allP A) (hitB C E) → cnt (allP A) (full C E) = 0) := by
    intro h
    exact ⟨cntZero fun p m n => h p m (atomSingle f n),
      fun l => cntZero fun p m n => h p m (atomFull f x l m n)⟩
  have big : 3 ≤ cnt (allP A) (hitB C E) →
      cnt (allP A) (single L E) + cnt (allP A) (full C E) ≤ 1 := by
    intro h
    rw [cntAdd (w:=fun p => single L E p ∨ full C E p) (fun _ => Iff.rfl) (fun _ m n => m.1 n.1.1)]
    apply le_trans _ (threeContact f.a (f.aa x) (contactA f x) rfl f.rem (f.rA x) h)
    exact cntMono fun _ _ m => m.elim (remoteSingle f) (remoteFull f)
  have two := smallSY f x
  have estimate : ∀ d j : ℕ, 10 ≤ d → (∀ p ∈ allP A, Long L p → 12 ≤ d ∧ 2 ≤ j) →
      (∑ p ∈ allP A, aCost L C E p) ≤ 31*cnt (allP A) (single L E) + 31*cnt (allP A) (full C E) +
      d*cnt (allP A) (part C E) + 26*cnt (allP A) (active L E) + 2*cnt (allP A) (used L C E) + 15*j := by
    intro d j ld hl
    have b := sum_le_sum (s:=allP A) fun p m => eachSmall f x m ld (hl p m)
    simp only [sum_add_distrib,sumFee,sum_const,smul_eq_mul,size] at b
    exact b
  by_cases v : 0 < cnt (allP A) (active L E)
  · obtain ⟨q,w,y⟩ := cntPos v
    have b := estimate 10 0 le_rfl fun _ m n => (noLong f x w y m n).elim
    by_cases h : 0 < cnt (allP A) (mate C A)
    · obtain ⟨a,c⟩ := quiet (quietMate f x w y h)
      omega
    omega
  by_cases g : ∃ p ∈ allP A, Long L p
  · obtain ⟨p,m,n⟩ := g
    obtain ⟨a,c⟩ := quiet (quietLong f x m n)
    have b := estimate 12 2 (by decide) fun _ _ _ => ⟨le_rfl,le_rfl⟩
    omega
  have b := estimate 12 0 (by decide) fun p m n => (g ⟨p,m,n⟩).elim
  omega

theorem aBudget (f : Frame G M L C E) (x : A ∈ C) :
    ∑ p ∈ allP A, aBill L C E A p ≤ 194 := by
  unfold aBill
  rw [sum_add_distrib,← mul_sum,sumFee]
  exact (Nat.lt_or_ge (cnt (allP A) (active L E)) 2).elim (fun h => aSmall f x (by omega)) (aMulti f x)

end
end BES.Eight
end
