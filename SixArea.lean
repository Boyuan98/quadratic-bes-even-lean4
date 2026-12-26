module
public import SixTable
@[expose] public section
namespace BES.Six
open Finset Block Chains Reserve TypeA TypeB Incidence Growth GlobalCount Charge LinkCount
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}
variable {C I L : Finset (Fam α)} {M P U Z H E : Fam α}
open External
variable {m n i j r d : ℕ} {b : Pack α} {D₁ D₂ : Finset (Pack α)}

noncomputable def extra (b : Pack α) := if b.a=2 then shadow (b.B \ b.X) \ b.area else ∅
noncomputable def region (b : Pack α) := b.area ∪ extra b

lemma shadowP : shadow G ⊆ allP G := filter_subset _ _
lemma extraShadow : extra b ⊆ shadow b.B := by
  unfold extra
  split
  · exact sdiff_subset.trans (shadowMono sdiff_subset)
  exact empty_subset _

lemma regionSub (h : Best m H b) : region b ⊆ allP b.B :=
  union_subset (allMono h.small) (extraShadow.trans shadowP)

lemma spareArea (a : Adm k H) (s : X ⊆ H) (t : Tight X) (l : B ⊆ H)
    (d : Disjoint B X) (w : B.card+X.card ≤ k) : 2*B.card ≤ (shadow B \ allP X).card := by
  obtain ⟨_,part⟩ := partitionExists B
  induction part with
  | empty => simp
  | @step S T _ br _ dis sep ih =>
    have c := card_union_of_disjoint dis
    obtain ⟨ds,dt⟩ := disjoint_union_left.mp d
    have sh := subset_union_left.trans l
    obtain ⟨z,y,_⟩ := branchCount a br sh (by omega)
    have b : (shadow S ∩ allP X).card ≤ 1 := by
      rcases (allP S ∩ allP X).eq_empty_or_nonempty with e|n
      · exact (card_le_card (inter_subset_inter shadowP (Subset.refl (allP X)))).trans
          (by rw [e];simp)
      exact (card_le_card (inter_subset_inter shadowP (Subset.refl (allP X)))).trans
        (meetGlue a sh z s t ds (by omega) n).2.2
    have h := card_sdiff_add_card_inter (shadow S) (allP X)
    have u := ih (subset_union_right.trans l) dt (by omega)
    rw [shadowUnion,union_sdiff_distrib,card_union_of_disjoint (Disjoint.mono sdiff_subset sdiff_subset sep)]
    omega

lemma tiny (h : Best m H b) (l : b.a ≤ 2) : b.X.card = 6 := by
  have := h.depth
  have := h.pos
  unfold Depth Pack.lo at *
  omega

lemma forty (a : Adm (6*m) H) (h : Best m H b) (e : b.a=2) :
    40 ≤ (region b).card := by
  have x := tiny h e.le
  have v : b.area.card = 28 := by
    unfold Pack.area allP
    rw [card_powersetCard,h.tight.2,x]
    decide
  have y := card_sdiff_add_card_eq_card h.small
  have c := h.card
  have := h.size
  have z := spareArea (B:=b.B \ b.X) a (h.small.trans h.sub) h.tight (sdiff_subset.trans h.sub)
    disjoint_sdiff_self_left (by omega)
  unfold region extra
  rw [ite_eq_left e,card_union_of_disjoint disjoint_sdiff_self_right]
  change 2*(b.B \ b.X).card ≤ (shadow (b.B \ b.X) \ b.area).card at z
  omega

lemma avoidLater (a : Adm (6*m) H) (h : Best m H b)
    {u : Pack α} (s : J ⊆ H \ b.B) (j : Best m J u) : Disjoint (extra b) u.area := by
  by_cases e : b.a=2
  · have ex : m ≠ 3 := fun y => by have := h.exc y;omega
    have w := h.max u.a j.size u.B { j.ladder with sub := j.sub.trans (s.trans sdiff_subset) } ex
    have t := tiny j (by omega)
    have o := outsideMax a h
    rw [ite_eq_right ex] at o
    have cut := o.excluded u.X (j.small.trans (j.sub.trans s)) t
    apply disjoint_left.mpr
    intro p i r
    obtain ⟨v,c⟩ := mem_powersetCard.mp (shadowP (extraShadow i))
    have y := card_le_card (subset_inter v (mem_powersetCard.mp r).1)
    rw [card_sdiff,j.tight.2] at cut
    omega
  simp [extra,e]

lemma areaLower (h : Best m H b) : 28 ≤ (region b).card := by
  have x : 6 ≤ b.X.card := by
    have := h.depth
    have := h.pos
    unfold Depth Pack.lo at *
    omega
  apply le_trans _ (card_le_card (show b.area ⊆ region b from subset_union_left))
  unfold Pack.area allP
  rw [card_powersetCard,h.tight.2]
  exact (by decide : 28 ≤ Nat.choose 8 2).trans (Nat.choose_le_choose _ (by omega))

lemma areaEnough (h : Best m H b) (e : b.a ≠ 2) : 66*b.a+9 ≤ 3*(region b).card := by
  have l := areaLower h
  by_cases sm : b.a ≤ 2
  · omega
  have u := card_le_card (show b.area ⊆ region b from subset_union_left)
  unfold Pack.area allP at u
  rw [card_powersetCard,h.tight.2] at u
  rcases h.depth with z|⟨_,i,z⟩
  · have x : 2 ≤ b.lo := by unfold Pack.lo;omega
    have y : b.a ≤ 2*b.lo := by unfold Pack.lo;omega
    rw [z,Nat.choose_two_right] at u
    rw [show 6*b.lo+2-1=6*b.lo+1 by omega] at u
    have t : 132*b.lo+9 ≤ 3*((6*b.lo+2)*(6*b.lo+1)/2) := by
      have : 2*(132*b.lo+9) ≤ 3*((6*b.lo+2)*(6*b.lo+1)) := by
        nlinarith [Nat.mul_le_mul_right b.lo x]
      omega
    omega
  rw [z,show Nat.choose (24+2) 2 = 325 by decide] at u
  unfold Pack.lo at i
  omega
end BES.Six
end
