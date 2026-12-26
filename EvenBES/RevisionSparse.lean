module
public import RevisionRules
@[expose] public section
/-!
The exact sparse allocation of Sections 10–11. The new proof
applies 8.3 to the paid requests. As a separate check, gainOf also
allows one to deduce the gain by monotonicity from Ten.cap.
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

def assign (Ξ : Finset (Model m L)) (C E : Finset (Fam α)) (p : Finset α) :=
  (weight Ξ C E p : ℝ)/150

theorem sparse101 (hm : 2 ≤ m) (h : Ordinary m L) (a : Clean L) (f : Guard L C E)
    (c : coherent Ξ) (e : Ξ.card = (prim L).card) :
    Weights (6*m) L (coeff m) (assign Ξ C E) := by
  have u := dominated a h hm c f
  have supp : ∀ p, assign Ξ C E p ≠ 0 → p ∈ pairs L (6*m) := by
    intro p n
    apply capSupport (C:=C) (E:=E) hm
    intro z
    have l := Nat.eq_zero_of_le_zero ((u p).trans z.le)
    exact n (by simp [assign,l])
  refine ⟨?_,supp,?_⟩
  · intro p
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num),(div_le_one (by norm_num : (0:ℝ)<150)).mpr ?_⟩
    exact_mod_cast (u p).trans capBound
  have b := exactMass (C:=C) (E:=E) a h hm c e
  rw [sum_subset (show pairs L (6*m) ⊆ allP L from filter_subset _ _)
    (fun p _ z => by by_contra n;exact z (supp p n))]
  simp only [assign,div_eq_mul_inv,← sum_mul,← Nat.cast_sum]
  rw [← div_eq_mul_inv,le_div_iff₀ (by norm_num : (0:ℝ)<150)]
  linarith

/-- In particular one may split each simple group equally when no
blocks are distinguished. -/
theorem lemma101 (hm : 2 ≤ m) (h : Ordinary m L)
    (ban : ∀ S ⊆ L, Tight S → S.card ≠ 4 ∧ S.card ≠ 6) :
    ∃ Ξ : Finset (Model m L), coherent Ξ ∧ Ξ.card = (prim L).card ∧
      Weights (6*m) L (coeff m) (assign Ξ ∅ ∅) := by
  have f : Guard L ∅ ∅ := by
    rintro _ _ _ _ _ _ _ ⟨⟨_,x,_⟩,_⟩
    exact notMem_empty _ x
  have a : Clean L := ⟨smallAdm h hm,ban⟩
  obtain ⟨Ξ,c,e⟩ := makeMarket a m
  exact ⟨Ξ,c,e,sparse101 hm h a f c e⟩

def update (C E : Finset (Fam α)) (w : Finset α → ℕ) (p : Finset α) : ℕ :=
  if inside C p ∨ inside E p then 150 else w p

theorem gainOf (a : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E)
    {w : Finset α → ℕ} (u : ∀ p, w p ≤ cap m L C E p) :
    (∑ p ∈ allP L, w p) + 450*(4*C.card+6*E.card) ≤
      ∑ p ∈ allP G, update C E w p := by
  have eq : ∑ p ∈ allP L, cap m L C E p = ∑ p ∈ allP G, cap m L C E p := by
    refine sum_subset (allMono f.ll) ?_
    intro p _ outside
    by_contra z
    exact outside ((show pairs L (6*m) ⊆ allP L from filter_subset _ _) (capSupport hm z))
  have inc : ∑ p ∈ allP L, w p ≤ ∑ p ∈ allP G, w p := sum_le_sum_of_subset (allMono f.ll)
  have y := sum_le_sum (s:=allP G) (fun p _ => show
      w p + raised m L C E p ≤ cap m L C E p + update C E w p by
    have := u p
    unfold raised update
    split <;> omega)
  rw [sum_add_distrib,sum_add_distrib] at y
  have z := Ten.gain a hm f
  omega

def restored (Ξ : Finset (Model m L)) (C E : Finset (Fam α)) (p : Finset α) :=
  (update C E (weight Ξ C E) p : ℝ)/150

theorem byBlocks (a : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E)
    (c : coherent Ξ) (e : Ξ.card = (prim L).card) :
    Weights (6*m) L (coeff m) (assign Ξ C E) ∧
    Weights (12*m) G (coeff m) (restored Ξ C E) ∧ Thin G (restored Ξ C E) ∧
      ∀ p, restored Ξ C E p ≠ 0 → p ∈ pairs G (6*m) := by
  have sub := restrictOrd (weaken a) f.ll
  have f' := guardFrame f
  have u := dominated f.clean sub hm c f'
  have h := exactMass (C:=C) (E:=E) f.clean sub hm c e
  have hc := (coeffBounds m).2
  refine ⟨sparse101 hm sub f.clean f' c e,?_⟩
  have supp : ∀ p, restored Ξ C E p ≠ 0 → p ∈ pairs G (6*m) := by
    intro p y
    by_cases v : inside C p ∨ inside E p
    · exact memPairs.mpr ((internal f v).elim (fun x => ⟨4,by omega,x⟩) (fun x => ⟨6,by omega,x⟩))
    apply monoPairs f.ll le_rfl
    apply capSupport (C:=C) (E:=E) hm
    intro z
    have l := Nat.eq_zero_of_le_zero ((u p).trans z.le)
    exact y (by simp [restored,update,v,l])
  have up : ∀ p, restored Ξ C E p ≠ 0 → p ∈ pairs G (12*m) :=
    fun _ z => monoPairs Subset.rfl (by omega) (supp _ z)
  refine ⟨⟨?_,up,?_⟩,?_,supp⟩
  · intro p
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num),(div_le_one (by norm_num : (0:ℝ)<150)).mpr ?_⟩
    exact_mod_cast (show update C E (weight Ξ C E) p ≤ 150 by
      unfold update;split;exact le_rfl;exact (u p).trans capBound)
  · rw [sum_subset (show pairs G (12*m) ⊆ allP G from filter_subset _ _)
      (fun p _ z => by by_contra n;exact z (up p n))]
    simp only [restored,div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,le_div_iff₀ (by norm_num : (0:ℝ)<150),← Nat.cast_sum]
    have cardG : (G.card:ℝ) = L.card + (4*(C.card:ℝ)+6*E.card) := by
      exact_mod_cast (show G.card = L.card + (4*C.card+6*E.card) by rw [f.six.count,f.four.count,add_assoc])
    have y : ((∑ p ∈ allP L, weight Ξ C E p : ℕ):ℝ) + 450*(4*(C.card:ℝ)+6*E.card) ≤
        ((∑ p ∈ allP G, update C E (weight Ξ C E) p : ℕ):ℝ) :=
      by exact_mod_cast (show (∑ p ∈ allP L, weight Ξ C E p) + 450*(4*C.card+6*E.card) ≤
        ∑ p ∈ allP G, update C E (weight Ξ C E) p from gainVia83 a hm f c e)
    have z := mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ 4*C.card+6*E.card by positivity)
    rw [cardG]
    linarith
  intro p n o t i j
  have v : ¬ (inside C p ∨ inside E p) := fun y => (internal f y).elim i j
  have z : (weight Ξ C E p : ℝ) ≤ 30 := by
    exact_mod_cast (u p).trans (capShort (mt (witnessUp f.ll) n) (mt (witnessUp f.ll) o)
      (mt (witnessUp f.ll) t))
  rw [restored,update,ite_eq_right v]
  linarith

theorem lemma111 (hm : 2 ≤ m) (a : Residual 12 m G) :
    ∃ w, Weights (12*m) G (coeff m) w ∧ Thin G w ∧
      ∀ p, w p ≠ 0 → p ∈ pairs G (6*m) := by
  obtain ⟨M,L,C,E,f⟩ := decompose a.small
  obtain ⟨Ξ,c,e⟩ := makeMarket f.clean m
  exact ⟨_,(byBlocks a hm f c e).2⟩

theorem light (hm : 2 ≤ m) : LightInput α m (coeff m) := by
  intro G a
  obtain ⟨w,b,t,_⟩ := lemma111 hm a
  exact ⟨w,b,t⟩

end
end BES.Revision.Sparse
end
