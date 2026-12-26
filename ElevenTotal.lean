module
public import ElevenA
@[expose] public section
namespace BES.Ten
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}
lemma countOwners (f : Frame G M L C E) (h : inside C p) :
    costA m L C E p + 150*(owners C p).card ≤
      150 + ∑ A ∈ owners C p, bill m L C E A p := by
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
    unfold bill fee
    rw [ite_eq_left (show mate C A p from ⟨D,y,n,v⟩),ite_eq_left (show mate C D p from ⟨A,x,n.symm,u⟩)]
    omega
  have eq : owners C p = {A} := by
    ext D
    rw [owns,mem_singleton]
    refine ⟨fun ⟨y,v⟩ => ?_,by rintro rfl;exact ⟨x,u⟩⟩
    by_contra n
    exact g ⟨D,y,Ne.symm n,v⟩
  rw [eq,card_singleton,sum_singleton,bill]
  omega


def raised (m : ℕ) (L : Fam α) (C E : Finset (Fam α)) (p : Finset α) :=
  if inside C p ∨ inside E p then 150 else cap m L C E p

lemma balance (f : Frame G M L C E) (p : Finset α) :
    cap m L C E p + 150*(owners C p).card + 150*(owners E p).card ≤
    raised m L C E p + (∑ A ∈ owners C p, bill m L C E A p) +
      ∑ _ ∈ owners E p, costB m L C E p := by
  by_cases y : inside E p
  · obtain ⟨B,h,v⟩ := y
    have i : inside E p := ⟨B,h,v⟩
    rw [onlyB f h v,card_singleton,sum_singleton,costB,raised,ite_eq_left
      (show inside C p ∨ inside E p from .inr i)]
    by_cases x : inside C p
    · have l := countOwners (m:=m) f x
      rw [costA,ite_eq_left i] at l
      rw [fee,ite_eq_left x]
      omega
    rw [Eight.none x,card_empty]
    omega
  rw [Eight.none y,card_empty]
  by_cases x : inside C p
  · have l := countOwners (m:=m) f x
    rw [costA,ite_eq_right y] at l
    simp only [raised,x,true_or,ite_true]
    omega
  simp [raised,x,y,Eight.none x]

theorem gain (a : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E) :
    (∑ p ∈ allP L, cap m L C E p) + 450*(4*C.card+6*E.card) ≤
      ∑ p ∈ allP G, raised m L C E p := by
  have u : ∀ A ∈ C, A ⊆ G := fun _ h => (f.aa h).sub
  have v : ∀ B ∈ E, B ⊆ G := fun _ h => (f.six.block _ h).sub
  have z := sum_le_sum (s:=allP G) (fun p _ => balance (m:=m) f p)
  simp only [sum_add_distrib,← mul_sum] at z
  rw [transposeCard u (i:=15) (fun _ x => (f.aa x).count),
    transposeCard v (i:=28) (fun _ y => (f.six.block _ y).count),
    transposeCost u (bill m L C E),transposeCost v (fun _ => costB m L C E)] at z
  have l := sum_le_sum_of_subset (f:=cap m L C E) (allMono f.ll)
  have ca := sum_le_sum (s:=C) fun _ h => budgetA a hm f h
  have cb := sum_le_sum (s:=E) fun _ h => budgetB a hm f h
  rw [sum_const,smul_eq_mul] at ca cb
  omega

lemma capSupport (hm : 2 ≤ m) (v : cap m L C E p ≠ 0) : p ∈ pairs L (6*m) := by
  apply memPairs.mpr
  by_cases z : p ∈ near L
  · rcases nr.mp z with w|w
    · exact ⟨1,by omega,w⟩
    exact ⟨2,by omega,w⟩
  by_cases y : Three L p (mark L p)
  · exact ⟨3,by omega,y.1.wit (lock y.2)⟩
  by_cases g : Long L p
  · obtain ⟨W,s,t,_⟩ := g
    exact ⟨5,by omega,s.wit (lock t)⟩
  have d : Deep m L p := by
    by_contra n
    simp [cap,z,y,tailFee,g,fee,n] at v
  obtain ⟨i,_,t⟩ := d.2.2.2
  exact ⟨i,t.high,t.first⟩

lemma capShort (n : ¬ Witness L p 1) (o : ¬ Witness L p 2) (t : ¬ Witness L p 3) :
    cap m L C E p ≤ 30 := by
  have z : p ∉ near L := fun y => (nr.mp y).elim n o
  have y : ¬ Three L p (mark L p) := fun w => t (w.1.wit (lock w.2))
  rw [cap,ite_eq_right z,ite_eq_right y]
  exact tailBound

def Mass (m : ℕ) (L : Fam α) (C E : Finset (Fam α)) (c : ℝ) :=
  150*c*L.card ≤ ((∑ p ∈ allP L, cap m L C E p : ℕ):ℝ)

theorem restore (a : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E)
    {c : ℝ} (hc : c ≤ 3) (h : Mass m L C E c) :
    let w := fun p => (raised m L C E p : ℝ)/150
    Weights (12*m) G c w ∧ Thin G w ∧
      ∀ p, w p ≠ 0 → p ∈ pairs G (6*m) := by
  let w := fun p => (raised m L C E p : ℝ)/150
  have supp : ∀ p, w p ≠ 0 → p ∈ pairs G (6*m) := by
    intro p y
    by_cases v : inside C p ∨ inside E p
    · exact memPairs.mpr ((internal f v).elim (fun x => ⟨4,by omega,x⟩) (fun x => ⟨6,by omega,x⟩))
    exact monoPairs f.ll le_rfl (capSupport (C:=C) (E:=E) hm fun z => y (by simp [w,raised,v,z]))
  have up : ∀ p, w p ≠ 0 → p ∈ pairs G (12*m) :=
    fun _ z => monoPairs Subset.rfl (by omega) (supp _ z)
  refine ⟨⟨?_,up,?_⟩,?_,supp⟩
  · intro p
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num),(div_le_one (by norm_num : (0:ℝ)<150)).mpr ?_⟩
    exact_mod_cast (show raised m L C E p ≤ 150 by unfold raised;split;exact le_rfl;exact capBound)
  · rw [sum_subset (show pairs G (12*m) ⊆ allP G from filter_subset _ _)
      (fun p _ z => by by_contra n;exact z (up p n))]
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,le_div_iff₀ (by norm_num : (0:ℝ)<150),← Nat.cast_sum]
    have e : (G.card:ℝ) = L.card + (4*(C.card:ℝ)+6*E.card) := by
      exact_mod_cast (show G.card = L.card + (4*C.card+6*E.card) by rw [f.six.count,f.four.count,add_assoc])
    have y : ((∑ p ∈ allP L, cap m L C E p : ℕ):ℝ) + 450*(4*(C.card:ℝ)+6*E.card) ≤
        ((∑ p ∈ allP G, raised m L C E p : ℕ):ℝ) := by exact_mod_cast gain a hm f
    have z := mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ 4*C.card+6*E.card by positivity)
    unfold Mass at h
    rw [e]
    linarith
  intro p n o t i j
  have v : ¬ (inside C p ∨ inside E p) := fun y => (internal f y).elim i j
  have z : (cap m L C E p : ℝ) ≤ 30 := by
    exact_mod_cast capShort (m:=m) (C:=C) (E:=E) (mt (witnessUp f.ll) n) (mt (witnessUp f.ll) o) (mt (witnessUp f.ll) t)
  dsimp only
  rw [raised,ite_eq_right v]
  linarith

end
end BES.Ten
end
