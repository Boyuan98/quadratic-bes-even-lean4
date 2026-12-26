module
public import RevisionPrimary
@[expose] public section
/-!
The allowance for each root is used just once. The case of
several large branches at a common root needs a single extra pair.
The final summation is adapted from TenGroup and TenMass.
-/
namespace BES.Revision.Sparse
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open BES.Tree BES.Ten BES.Ten.Model
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α}
  {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}
  {U W₀ P₀ I₀ J₀ : Shape} {x y z : Node}
  {t v : Model m L} {Ξ : Finset (Model m L)}

theorem chooseExtra (a : Clean L) (x : t ∈ Ξ) (c : t.Cross B) :
    (extra Ξ t.R).Nonempty := by
  obtain ⟨s,l⟩ := c.five a
  obtain ⟨p,v⟩ := card_pos.mp (show 0 < (locks (t.mix B)).card by omega)
  have k : p ∈ extraPairs Ξ t.R := mem_filter.mpr ⟨allMono s.sub (lock v),t,x,rfl,B,c,v⟩
  rw [← card_pos,extraCount,ite_eq_left (show (extraPairs Ξ t.R).Nonempty from ⟨p,k⟩)]
  decide

lemma crossCredit (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (x : crossPair Ξ p) : 300 ≤ credit Ξ C E p := by
  obtain ⟨_,_,_,c,w⟩ := crossInfo x
  by_cases n : p ∈ near L
  · have y := (c.available a h hm w).2 n
    rw [credit,ite_eq_left n,bank,ite_eq_left n,
      ite_eq_right (not_or.mpr ⟨freeShadow a (c.five a).1 w (.inr rfl),not_not.mpr y⟩)]
  have k : 10 ≤ factor m := by
    have s := (Rec.bounds (3*m) (by omega)).1
    have t' := Nat.factorial_le (show 3 ≤ 3*m by omega)
    rw [show Nat.factorial 3 = 6 from rfl] at t'
    unfold factor;omega
  rw [credit,ite_eq_right n,units,ite_eq_left (.inr x)]
  omega

lemma extraAvailable (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (x : t ∈ Ξ) (c : t.Cross B) : 300 ≤ ∑ p ∈ extra Ξ t.R, credit Ξ C E p := by
  obtain ⟨p,y⟩ := chooseExtra a x c
  have root : t.R ∈ ones L := mem_filter.mpr ⟨branchMem.mpr t.first.1.1,t.first.1.2⟩
  have z : crossPair Ξ p := ⟨_,root,y⟩
  exact (crossCredit a h hm z).trans (single_le_sum (fun _ _ => Nat.zero_le _) y)

lemma extraSeparate (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) :
    (branches L : Set (Fam α)).PairwiseDisjoint (extra Ξ) :=
  fun _ i _ j n => Disjoint.mono extraSub extraSub (extraPW a h hm i j n)

lemma rootCost (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (c : coherent Ξ) (x : R ∈ ones L) :
    (∑ t ∈ bunch Ξ R, tax t) ≤ 150 + ∑ p ∈ extra Ξ R, credit Ξ C E p := by
  have r : Root L R := ⟨branchMem.mp (mem_filter.mp x).1,(mem_filter.mp x).2⟩
  have d : (bunch Ξ R).card ≤ 3 := by
    apply le_trans _ (bounds a r).1
    apply card_le_card_of_injOn (fun t : Model m L => t.D)
    · intro t m
      have e := (mem_filter.mp m).2
      exact mem_filter.mpr ⟨branchMem.mpr t.first.2.1.1,e ▸ t.first⟩
    exact fun _ u _ v y => c (mem_filter.mp u).1 (mem_filter.mp v).1 y
  have z := sum_le_sum (s:=bunch Ξ R) (fun t _ => show tax t ≤ 150 by unfold tax;split <;> omega)
  rw [sum_const,smul_eq_mul] at z
  by_cases b : (bunch Ξ R).card ≤ 1
  · omega
  by_cases y : ∃ t ∈ bunch Ξ R, t.Big
  · obtain ⟨t,k,u⟩ := y
    obtain ⟨v,w,n⟩ := alt (show 2 ≤ (bunch Ξ R).card by omega) t
    obtain ⟨o,e⟩ := mem_filter.mp k
    obtain ⟨i,j⟩ := mem_filter.mp w
    have g : t.Cross v.D := ⟨by rw [e,← j];exact v.first,fun m => n (c o i m.symm),u⟩
    have s := extraAvailable (C:=C) (E:=E) a h hm o g
    rw [e] at s
    omega
  rw [sum_eq_zero (fun t m => show tax t = 0 from ite_eq_right (fun k => y ⟨t,m,k⟩))]
  omega

lemma rootSum (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (c : coherent Ξ) :
    ∑ t ∈ Ξ, tax t ≤ 150*(ones L).card + ∑ R ∈ ones L, ∑ p ∈ extra Ξ R, credit Ξ C E p := by
  have z := sum_le_sum (s:=ones L) (fun _ x => rootCost (C:=C) (E:=E) a h hm c x)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm] at z
  have d : (ones L : Set (Fam α)).PairwiseDisjoint (bunch Ξ) := by
    intro R _ S _ n
    exact disjoint_left.mpr fun _ i j => n ((mem_filter.mp i).2.symm.trans (mem_filter.mp j).2)
  have sub : Ξ ⊆ (ones L).biUnion (bunch Ξ) := by
    intro t x
    exact mem_biUnion.mpr ⟨t.R,mem_filter.mpr ⟨branchMem.mpr t.first.1.1,t.first.1.2⟩,mem_filter.mpr ⟨x,rfl⟩⟩
  rw [← sum_biUnion d] at z
  exact (sum_le_sum_of_subset sub).trans z

lemma payOnce (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (c : coherent Ξ) :
    (∑ t ∈ Ξ, proceeds Ξ C E t) + (∑ t ∈ Ξ, tax t) ≤ 150*(ones L).card +
      (∑ p ∈ allP L, Model.low Ξ C E p)*factor m + ∑ p ∈ allP L, credit Ξ C E p := by
  have ls : ∀ t ∈ Ξ, t.small ⊆ allP L :=
    fun t _ _ v => allMono (firstBox a t.first).1.sub (lock v)
  have l := Nat.mul_le_mul_right (factor m) (collect (disSmall a c) ls (Model.low Ξ C E))
  have pw : (ones L : Set (Fam α)).PairwiseDisjoint (extra Ξ) :=
    fun _ i _ j n => extraSeparate a h hm (mem_filter.mp i).1 (mem_filter.mp j).1 n
  have d : Disjoint (Ξ.biUnion high) ((ones L).biUnion (extra Ξ)) := by
    apply disjoint_left.mpr
    intro p i j
    obtain ⟨v,_,y⟩ := mem_biUnion.mp i
    obtain ⟨R,_,z⟩ := mem_biUnion.mp j
    obtain ⟨_,t,_,_,B,k,x⟩ := mem_filter.mp (extraSub z)
    exact k.off a h hm x v y
  have s : Ξ.biUnion high ∪ (ones L).biUnion (extra Ξ) ⊆ allP L := by
    refine union_subset (biUnion_subset.mpr ?_) (biUnion_subset.mpr fun _ _ => extraSub.trans (filter_subset _ _))
    intro t _ p y
    obtain ⟨U,k,rfl⟩ := highMem.mp y
    obtain ⟨b,u⟩ := k.1.box a h
    exact allMono b.sub u
  have z := sum_le_sum_of_subset (f:=credit Ξ C E) s
  rw [sum_union d,sum_biUnion (disHigh a h hm c),sum_biUnion pw] at z
  have y := rootSum (C:=C) (E:=E) a h hm c
  unfold proceeds fund
  rw [sum_add_distrib,← sum_mul]
  omega

theorem primarySum (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (c : coherent Ξ) (e : Ξ.card = (prim L).card) :
    (prim L).card * (150*factor m) ≤ 300*(prim L).card + 150*(ones L).card +
      (∑ p ∈ allP L, Model.low Ξ C E p)*factor m + ∑ p ∈ allP L, credit Ξ C E p := by
  have z := sum_le_sum (s:=Ξ) fun _ x => perPrimary (C:=C) (E:=E) a h hm c x
  change _ ≤ ∑ t ∈ Ξ, (proceeds Ξ C E t + 300 + tax t) at z
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,e] at z
  have := payOnce (C:=C) (E:=E) a h hm c
  omega

theorem exactTotal (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) (c : coherent Ξ)
    (e : Ξ.card = (prim L).card) :
    (450*factor m-150)*L.card ≤ (∑ p ∈ allP L, weight Ξ C E p)*factor m := by
  have y := coverBase (Ξ:=Ξ) (C:=C) (E:=E) a hm
  have z := primarySum (C:=C) (E:=E) a h hm c e
  have w := sum_congr (s₁:=allP L) rfl (fun p _ => splitWeight (Ξ:=Ξ) (C:=C) (E:=E) a h hm p)
  simp only [sum_add_distrib,← sum_mul] at w
  omega

theorem exactMass (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) (c : coherent Ξ)
    (e : Ξ.card = (prim L).card) :
    150*coeff m*L.card ≤ ((∑ p ∈ allP L, weight Ξ C E p : ℕ):ℝ) := by
  have z := exactTotal (C:=C) (E:=E) a h hm c e
  have y : 150 ≤ 450*factor m := by have := fac hm;omega
  have k : (450*(factor m:ℝ)-150)*L.card ≤
      ((∑ p ∈ allP L, weight Ξ C E p : ℕ):ℝ)*factor m := by
    have v := Nat.cast_le (α:=ℝ) |>.mpr z
    push_cast [Nat.cast_sub y] at v
    rw [Nat.cast_sum];exact v
  have l : (0:ℝ) < factor m := by exact_mod_cast (show 0 < factor m by have := fac hm;omega)
  apply le_of_mul_le_mul_right _ l
  have r : coeff m * factor m = 3*(factor m:ℝ) - 1 := by
    have e : (factor m:ℝ) = 2*(BES.D (12*m):ℝ)+1 := by exact_mod_cast scale m
    rw [coeff,← e,sub_mul,div_mul_cancel₀ _ l.ne']
  calc
    _ = (450*(factor m:ℝ)-150)*L.card := by
      convert congrArg (fun x : ℝ => 150*x*L.card) r using 1 <;> ring
    _ ≤ _ := k

end
end BES.Revision.Sparse
end
