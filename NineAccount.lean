module
public import NineRegion
@[expose] public section
namespace BES.Nine
open Finset Block Incidence Six LinkCount External
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q : Finset α}
variable {d m i j k n : ℕ} {b u : Pack α} {I E : Finset (Pack α)}
variable {c r l : ℝ}

-- Z is the union of the retained pairs. The overlap correction counts
-- only repeated inner pairs. The unretained shadow need not be stored.
structure Ledger (d m : ℕ) (c r l : ℝ) (H G Z : Fam α) (I : Finset (Pack α))
    (w : Finset α → ℝ) : Prop where
  sub : G ⊆ H
  final : Residual d m G
  wt : Weights (d*m) G c w
  loc : Local d m G r l w
  valid : Z ⊆ pairs H (d*m)
  source : Z ⊆ shadow H ∪ base I
  light : ∀ p ∈ Z, w p ≤ r
  steps : ∀ u ∈ I, ∃ J ⊆ H, Pick d m J u
  sep : (I : Set (Pack α)).PairwiseDisjoint Pack.B
  budget : c * H.card + I.card + (base I).card ≤ c * G.card + (1-r)*Z.card + volume I
variable {w : Finset α → ℝ}
lemma Ledger.ready (z : Ledger d m c r l H G Z I w) (u : Pack α) (h : u ∈ I) : Ready d m H u := by
  obtain ⟨J,s,y⟩ := z.steps u h
  exact ⟨y.sub.trans s,y.size,y.kind⟩

lemma revive (a : Adm (d*m) H) (v : Params d m c r l) (h : Pick d m H b)
    (z : Ledger d m c r l (H \ b.B) G Z I w) :
    Ledger d m c r l H G (keep d b (H \ b.B) w r ∪ Z) (insert b I) w := by
  let N := keep d b (H \ b.B) w r
  have inc : N ⊆ zone d b := sdiff_subset
  have cold : ∀ p ∈ N, w p ≤ r ∧ p ∉ shadow (H \ b.B) := by
    intro p y
    have no : ¬ (r < w p ∨ p ∈ shadow (H \ b.B)) := fun g =>
      (mem_sdiff.mp y).2 (mem_filter.mpr ⟨zoneSub h (inc y),g⟩)
    exact ⟨le_of_not_gt (fun x => no (.inl x)),fun x => no (.inr x)⟩
  have d₁ : ∀ u ∈ I, Disjoint b.B u.B :=
    fun u i => Disjoint.mono_right (z.ready u i).sub disjoint_sdiff_self_right
  have out : b ∉ I := by
    intro i
    obtain ⟨e,m⟩ := h.top.1
    exact disjoint_left.mp (d₁ b i) m m
  have dis : Disjoint (spare d b) (base I) := by
    apply disjoint_left.mpr
    intro p y x
    obtain ⟨u,i,j⟩ := mem_biUnion.mp x
    obtain ⟨J,s,g⟩ := z.steps u i
    exact disjoint_left.mp (later a v.hd h s g) y j
  have dup : N ∩ Z ⊆ b.area ∩ base I := by
    intro p y
    obtain ⟨i,j⟩ := mem_inter.mp y
    have e := (mem_union.mp (z.source j)).resolve_left (cold p i).2
    exact mem_inter.mpr ⟨(mem_union.mp (inc i)).resolve_right (fun g => disjoint_left.mp dis g e),e⟩
  have eq : base (insert b I) = b.area ∪ base I := by unfold base;rw [biUnion_insert]
  refine ⟨z.sub.trans sdiff_subset,z.final,z.wt,z.loc,union_subset (inc.trans (zonePairs h))
    (z.valid.trans (monoPairs sdiff_subset le_rfl)),?_,?_,?_,?_,?_⟩
  · rw [eq]
    intro p y
    rcases mem_union.mp y with i|j
    · exact (mem_union.mp (inc i)).elim (fun x => mem_union_right _ (mem_union_left _ x))
        (fun x => mem_union_left _ (shadowMono h.sub (spareShadow x)))
    exact (mem_union.mp (z.source j)).elim (fun x => mem_union_left _ (shadowMono sdiff_subset x))
      (fun x => mem_union_right _ (mem_union_right _ x))
  · intro p y
    exact (mem_union.mp y).elim (fun x => (cold _ x).1) (z.light _)
  · intro u i
    rcases mem_insert.mp i with rfl|y
    · exact ⟨H,Subset.rfl,h⟩
    obtain ⟨J,s,g⟩ := z.steps u y
    exact ⟨J,s.trans sdiff_subset,g⟩
  · intro u i t j ne
    rcases mem_insert.mp i with rfl|x <;> rcases mem_insert.mp j with rfl|y
    · contradiction
    · exact d₁ _ y
    · exact (d₁ _ x).symm
    · exact z.sep x y ne
  have vr : volume (insert b I) = b.area.card + volume I := sum_insert out
  rw [eq,vr,card_insert_of_notMem out]
  have gain := stepCost a v h z.sub z.loc
  have count : ((N.card:ℝ) + Z.card) ≤ ((N ∪ Z).card:ℝ) + (b.area ∩ base I).card := by
    exact_mod_cast (by have := card_union_add_card_inter N Z;have := card_le_card dup;omega :
      N.card + Z.card ≤ (N ∪ Z).card + (b.area ∩ base I).card)
  have pay := mul_le_mul_of_nonneg_left count (sub_nonneg.mpr v.lt.le)
  have saved := mul_nonneg v.nonneg (Nat.cast_nonneg (α:=ℝ) (b.area ∩ base I).card)
  have area : ((b.area ∪ base I).card:ℝ) + (b.area ∩ base I).card = (b.area.card:ℝ) + (base I).card :=
    by exact_mod_cast card_union_add_card_inter b.area (base I)
  have edge : ((H \ b.B).card:ℝ) + b.B.card = (H.card:ℝ) := by exact_mod_cast card_sdiff_add_card_eq_card h.sub
  simp only [Nat.cast_add,Nat.cast_one]
  unfold N at *
  linarith only [gain,pay,saved,area,congrArg (fun x => c*x) edge,z.budget]

theorem peel (a : Adm (d*m) H) (v : Params d m c r l) (input : Input α d m c r l) :
    ∃ G Z I w, Ledger d m c r l H G Z I w := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases stop : Residual d m H
    · obtain ⟨w,h,y⟩ := input H stop
      exact ⟨H,∅,∅,w,Subset.rfl,stop,h,y,empty_subset _,empty_subset _,by simp,by simp,by simp,
        by simp [base,volume]⟩
    obtain ⟨b,h⟩ := pick a v.hm stop
    obtain ⟨G,Z,I,w,z⟩ := ih _ (sdiff_ssubset h.sub h.top.1) (restricted a sdiff_subset)
    exact ⟨_,_,_,_,revive a v h z⟩

lemma raiseMass (s : G ⊆ H) (wt : Weights k G c w) (inc : Z ⊆ pairs H k)
    (low : ∀ p ∈ Z, w p ≤ r) :
    c * G.card + (1-r)*Z.card ≤ ((pairs H k).card:ℝ) := by
  have total := wt.mass.trans (sum_le_sum_of_subset_of_nonneg (monoPairs s le_rfl)
    (fun p _ _ => (wt.val p).1))
  have inside := sum_le_sum low
  have rest := sum_le_sum (s:=pairs H k \ Z) (fun p _ => (wt.val p).2)
  rw [← sum_sdiff inc] at total
  rw [sum_const,nsmul_eq_mul] at inside rest
  have e : ((pairs H k \ Z).card:ℝ) + Z.card = ((pairs H k).card:ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card inc
  linarith

theorem theorem91 (v : Params d m c r l) (input : Input α d m c r l)
    (a : Adm (d*m) H) : c * H.card ≤ ((pairs H (d*m)).card:ℝ) := by
  obtain ⟨G,Z,I,w,z⟩ := peel a v input
  have b : (volume I:ℝ) ≤ ((base I).card:ℝ) + I.card := by
    exact_mod_cast overlap a z.ready z.sep
  have y := raiseMass z.sub z.wt z.valid z.light
  linarith only [b,y,z.budget]

end
end BES.Nine
end
