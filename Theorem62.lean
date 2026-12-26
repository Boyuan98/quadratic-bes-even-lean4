module
public import SixGain
@[expose] public section
namespace BES.Six
open Finset Block Chains Reserve TypeA TypeB Incidence Growth GlobalCount Charge LinkCount
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}
variable {C I L : Finset (Fam α)} {M P U Z H E : Fam α}
open External
variable {m n i j r d : ℕ} {b : Pack α} {D₁ D₂ : Finset (Pack α)}

structure Account (m : ℕ) (H G M D : Fam α) (L : Finset (Pack α)) : Prop where
  sub : G ⊆ H
  marks : ∀ p ∈ M, Nested G p
  extraSub : D ⊆ shadow H
  steps : ∀ u ∈ L, ∃ J ⊆ H, Best m J u
  sep : (L : Set (Pack α)).PairwiseDisjoint Pack.B
  budget : 11*H.card + toll m*L.card + 4*(base L).card ≤ score G M (D ∪ base L) + 4*volume L

lemma Account.good (w : Account m H G M D D₁) (u : Pack α) (r : u ∈ D₁) : OK m H u := by
  obtain ⟨J,s,h⟩ := w.steps u r
  exact {h.toOK with sub := h.sub.trans s}

lemma restore (a : Adm (6*m) H) (h : Best m H b) (w : Account m (H \ b.B) G M D D₁) :
    Account m H G M (extra b ∪ D) (insert b D₁) := by
  classical
  have d : ∀ u ∈ D₁, Disjoint b.B u.B := fun u i =>
    Disjoint.mono_right (w.good u i).sub disjoint_sdiff_self_right
  have out : b ∉ D₁ := by
    intro i
    obtain ⟨e,m⟩ := h.top.1
    exact disjoint_left.mp (d b i) m m
  have dis : Disjoint (extra b) (base D₁) := by
    apply disjoint_left.mpr
    intro p v y
    obtain ⟨u,i,j⟩ := mem_biUnion.mp y
    obtain ⟨J,s,z⟩ := w.steps u i
    exact disjoint_left.mp (avoidLater a h s z) v j
  refine ⟨w.sub.trans sdiff_subset,w.marks,
    union_subset (extraShadow.trans (shadowMono h.sub)) (w.extraSub.trans (shadowMono sdiff_subset)),?_,?_,?_⟩
  · intro u i
    rcases mem_insert.mp i with rfl|y
    · exact ⟨H,Subset.rfl,h⟩
    obtain ⟨J,s,z⟩ := w.steps u y
    exact ⟨J,s.trans sdiff_subset,z⟩
  · intro u i v j ne
    rcases mem_insert.mp i with rfl|x <;> rcases mem_insert.mp j with rfl|y
    · contradiction
    · exact d _ y
    · exact (d _ x).symm
    · exact w.sep x y ne
  have e : region b ∩ base D₁ = b.area ∩ base D₁ := by
    ext p
    simp only [region,mem_inter,mem_union]
    have z : p ∈ extra b → p ∈ base D₁ → False := fun i j => disjoint_left.mp dis i j
    tauto
  have x := gain (P:=base D₁) a h w.sub w.marks w.extraSub
  rw [e] at x
  have eq : base (insert b D₁) = b.area ∪ base D₁ := by unfold base;rw [biUnion_insert]
  have vr : volume (insert b D₁) = b.area.card + volume D₁ := sum_insert out
  have swap : extra b ∪ D ∪ (b.area ∪ base D₁) = region b ∪ (D ∪ base D₁) := by
    unfold region;ac_rfl
  rw [eq,vr,swap,card_insert_of_notMem out,mul_add,mul_one]
  have v := w.budget
  have c := card_sdiff_add_card_eq_card h.sub
  have y := card_union_add_card_inter b.area (base D₁)
  have := h.card
  omega

theorem remove (a : Adm (6*m) H) (hm : 2 ≤ m) :
    ∃ G M D L, Account m H G M D L := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases no : NoSix H
    · obtain ⟨M,t,c⟩ := precise61 a (by omega) (by omega) no
      refine ⟨H,M,∅,∅,Subset.rfl,t,empty_subset _,by simp,by simp,?_⟩
      simpa [base,volume,score] using c
    obtain ⟨b,h⟩ := best hm no
    have lt : H \ b.B ⊂ H := by
      obtain ⟨e,i⟩ := h.top.1
      exact ⟨sdiff_subset,fun u => (mem_sdiff.mp (u (h.sub i))).2 i⟩
    obtain ⟨G,M,D,L,w⟩ := ih _ lt (restricted a sdiff_subset)
    exact ⟨_,_,_,_,restore a h w⟩

theorem theorem62 (a : Adm (6*m) H) (hm : 2 ≤ m) :
    11*H.card ≤ 4*(V H).card.choose 2 := by
  obtain ⟨G,M,D,L,w⟩ := remove a hm
  have r := repeats a w.good w.sep
  have v : base L ⊆ allP H :=
    biUnion_subset.mpr fun u i => allMono ((w.good u i).small.trans (w.good u i).sub)
  have z := finalScore w.sub (union_subset (w.extraSub.trans shadowP) v) w.marks
  have l := w.budget
  rw [show (allP H).card = (V H).card.choose 2 by unfold allP;rw [card_powersetCard]] at z
  omega

theorem finite62 (hk : 12 ≤ k) (six : 6 ∣ k) {F : Fam (Fin n)} (a : Adm k F) :
    11*F.card ≤ 4*n.choose 2 := by
  obtain ⟨m,rfl⟩ := six
  have v := card_le_card (subset_univ (V F))
  rw [card_univ,Fintype.card_fin] at v
  exact (theorem62 a (by omega)).trans (Nat.mul_le_mul_left 4 (Nat.choose_le_choose 2 v))

theorem upper62 (hk : 12 ≤ k) (six : 6 ∣ k) :
    Filter.limsup (admDensity k) Filter.atTop ≤ (2:ℝ)/11 := by
  rw [show (2:ℝ)/11 = 1/(2*(11/4)) by norm_num]
  apply finiteUpper (by norm_num)
  intro n H a
  have c : 11*(H.card:ℝ) ≤ 4*(n.choose 2:ℝ) := by exact_mod_cast finite62 hk six a
  linarith

theorem limit62 (hm : 2 ≤ m) (red : Reduction (6*m)) :
    ∃ c : ℝ, Filter.Tendsto (density (6*m)) Filter.atTop (nhds c) ∧ c ≤ 2/11 :=
  ⟨_,red,upper62 (by omega) (by omega)⟩
#print axioms restore
#print axioms remove
#print axioms theorem62
#print axioms finite62
#print axioms upper62
#print axioms limit62
end BES.Six
end
