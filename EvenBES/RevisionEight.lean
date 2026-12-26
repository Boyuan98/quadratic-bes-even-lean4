module
public import RevisionSevenReal
public import RevisionReturnI
public import RevisionReturnB
@[expose] public section
/-!
Section 8. The new common four-block argument also bounds the cost of
the earlier score. The sharpened six-block bound leaves four extra units per block.
The dominated function uses only the groups of Section 7.
-/
namespace BES.Revision.RowOne
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open BES.Revision.Sparse
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α}
  {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}


def addBack (C E : Finset (Fam α)) (w : Finset α → ℕ) (p : Finset α) :=
  if inside C p ∨ inside E p then 31 else w p

theorem gainOf (f : Frame G M L C E) {w : Finset α → ℕ}
    (limit : ∀ p, w p ≤ score L (splitPay C E) p) :
    (∑ p ∈ allP L, w p) + 92*(4*C.card+6*E.card) + 4*E.card ≤ ∑ p ∈ allP G, addBack C E w p := by
  have u : ∀ A ∈ C, A ⊆ G := fun _ h => (f.aa h).sub
  have v : ∀ B ∈ E, B ⊆ G := fun _ h => (f.six.block _ h).sub
  have localCost : ∀ p,
    2*w p + 62*(owners C p).card + 62*(owners E p).card ≤
    2*addBack C E w p + (∑ A ∈ owners C p, aBill L C E A p) +
      2*∑ B ∈ owners E p, bCost C L (splitPay C E) B p := by
    intro p
    have b := payPair f p
    have l := limit p
    unfold finalW at b
    unfold addBack
    split_ifs at * <;> omega
  have z := sum_le_sum (s:=allP G) (fun p _ => localCost p)
  simp only [sum_add_distrib,← mul_sum] at z
  rw [transposeCard u (i:=15) (fun _ x => (f.aa x).count),
    transposeCard v (i:=28) (fun _ y => (f.six.block _ y).count),
    transposeCost u (aBill L C E),transposeCost v (bCost C L (splitPay C E))] at z
  have l := sum_le_sum_of_subset (f:=w) (allMono f.ll)
  have a := sum_le_sum (s:=C) fun _ h => Return.fourBudgetI f h
  have b := sum_le_sum (s:=E) fun _ h => Return.sixBudgetI f h (fairPay C E)
  rw [sum_const,smul_eq_mul] at a b
  omega

def afterBlocks (L : Fam α) (C E : Finset (Fam α)) :=
  addBack C E (initial L (splitPay C E))

theorem restoredWithSlack (f : Frame G M L C E) :
    92*G.card + 4*E.card ≤ ∑ p ∈ allP G, afterBlocks L C E p := by
  have g := gainOf f (dominated f.clean (splitPay C E))
  have l := integer71 f.clean (fairPay C E)
  have i := f.six.count
  have j := f.four.count
  unfold afterBlocks
  omega

theorem restoredMass (f : Frame G M L C E) :
    92*G.card ≤ ∑ p ∈ allP G, afterBlocks L C E p := by
  have := restoredWithSlack f
  omega

theorem supportedAbove (f : Frame G M L C E) (p : Finset α) :
    afterBlocks L C E p ≤ 31 ∧
    (afterBlocks L C E p ≠ 0 → p ∈ pairs G 6) ∧
    (¬ Witness G p 1 → ¬ Witness G p 2 → ¬ Witness G p 3 → ¬ Witness G p 4 →
      ¬ Witness G p 6 → afterBlocks L C E p ≤ 2) := by
  have z : afterBlocks L C E p ≤ finalW L C E p := by
    unfold afterBlocks addBack finalW
    split
    · exact le_rfl
    exact dominated f.clean _ _
  obtain ⟨b,s,l⟩ := supported f p
  exact ⟨z.trans b,fun n => s fun eq => n (Nat.eq_zero_of_le_zero (z.trans eq.le)),
    fun u v w x y => z.trans (l u v w x y)⟩

theorem precise81 (a : Adm 12 G) :
    ∃ w : Finset α → ℝ, (∀ p, 0 ≤ w p ∧ w p ≤ 1) ∧
      (∀ p, w p ≠ 0 → p ∈ pairs G 6) ∧
      (∀ p, ¬ Witness G p 1 → ¬ Witness G p 2 → ¬ Witness G p 3 → ¬ Witness G p 4 →
        ¬ Witness G p 6 → w p ≤ 2/31) ∧
      92*(G.card:ℝ)/31 ≤ ∑ p ∈ (V G).powersetCard 2, w p := by
  obtain ⟨M,L,C,E,f⟩ := decompose a
  refine ⟨fun p => (afterBlocks L C E p:ℝ)/31,?_,?_,?_,?_⟩
  · intro p
    have k : (afterBlocks L C E p:ℝ) ≤ 31 := by exact_mod_cast (supportedAbove f p).1
    exact ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num),(div_le_one (by norm_num : (0:ℝ)<31)).mpr k⟩
  · intro p n
    exact (supportedAbove f p).2.1 (fun z => n (by simp [z]))
  · intro p n m i j k
    apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 31)
    exact_mod_cast (supportedAbove f p).2.2 n m i j k
  · simp only [div_eq_mul_inv,← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ (31:ℝ)⁻¹)
    exact_mod_cast restoredMass f

/-- Extend any prescribed family of edge-disjoint tight six-sets
    to a maximal family, retaining all prescribed members. -/
lemma extendSix (sub : ∀ B ∈ E, Box G B 6) (pw : (E : Set (Fam α)).PairwiseDisjoint id) :
    ∃ M D, E ⊆ D ∧ Strip G M D 6 := by
  let R := E.biUnion id
  have rem : R ⊆ G := biUnion_subset.mpr fun _ m => (sub _ m).sub
  have live : ∀ B ∈ E, B ⊆ R := fun B m _ x => mem_biUnion.mpr ⟨B,m,x⟩
  have size : R.card = 6*E.card := by
    unfold R
    rw [card_biUnion pw]
    have eq : ∀ B ∈ E, (id B).card = 6 := fun _ m => (sub _ m).c
    rw [sum_congr rfl eq,sum_const,smul_eq_mul,mul_comm]
  obtain ⟨M,D,s⟩ := strip (G \ R) 6
  have diff : Disjoint R (G \ R) := disjoint_sdiff_self_right
  have apart : ∀ B ∈ E, ∀ A ∈ D, Disjoint B A :=
    fun _ m _ h => Disjoint.mono (live _ m) (s.block _ h).sub diff
  have sep : Disjoint E D := by
    apply disjoint_left.mpr
    intro B h u
    obtain ⟨e,v⟩ := (sub B h).t.1
    exact disjoint_left.mp (apart _ h _ u) v v
  refine ⟨M,E ∪ D,subset_union_left,s.sub.trans sdiff_subset,?_,?_,?_,?_,s.stop⟩
  · intro B h
    rcases mem_union.mp h with u|u
    · exact sub _ u
    exact liftBox (s.block _ u) sdiff_subset
  · intro B h
    rcases mem_union.mp h with u|u
    · exact Disjoint.mono (live _ u) s.sub diff
    exact s.sep _ u
  · intro B h A t n
    rcases mem_union.mp h with u|u <;> rcases mem_union.mp t with v|v
    · exact pw u v n
    · exact apart _ u _ v
    · exact (apart _ v _ u).symm
    exact s.pw u v n
  rw [card_union_of_disjoint sep]
  have c := s.count
  rw [card_sdiff_of_subset rem] at c
  have := card_le_card rem
  omega

/-- A strengthening for every packing of tight six-sets.
    No maximality condition occurs in this statement. -/
theorem packingSlack (a : Adm 12 G) (sub : ∀ B ∈ E, B ⊆ G ∧ Tight B ∧ B.card = 6)
    (pw : (E : Set (Fam α)).PairwiseDisjoint id) :
    92*G.card + 4*E.card ≤ 31*(pairs G 6).card := by
  obtain ⟨M,D,h,x⟩ := extendSix (G:=G) (fun B m =>
    ⟨(sub B m).1, (sub B m).2.1,(sub B m).2.2⟩) pw
  obtain ⟨L,C,y⟩ := strip M 4
  have f : Frame G M L C D := ⟨a,x,y⟩
  have s : pairs G 6 ⊆ allP G := filter_subset _ _
  have r : (∑ p ∈ pairs G 6, afterBlocks L C D p) = ∑ p ∈ allP G, afterBlocks L C D p := by
    apply sum_subset s
    intro p _ n
    by_contra v
    exact n ((supportedAbove f p).2.1 v)
  have loss := restoredWithSlack f
  rw [← r] at loss
  have z := sum_le_sum (s:=pairs G 6) fun p _ => (supportedAbove f p).1
  rw [sum_const,smul_eq_mul,mul_comm] at z
  have := card_le_card h
  omega

theorem theorem81 (a : Adm 12 G) : 92*G.card ≤ 31*(V G).card.choose 2 := by
  have h := packingSlack (E:=∅) a (by simp) (by simp)
  have l := Construct.pcount G 6
  omega

end
end BES.Revision.RowOne
end
