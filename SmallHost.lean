module
public import SmallPoint
@[expose] public section
namespace BES.Small
open Finset Block Incidence GlobalCount
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α] {k n t i j : ℕ}
  {G B C D E A S T X Y R W : Fam α} {e f g p q z : Finset α}
  {I J : Finset (Fam α)}

structure Host (G D : Fam α) (e : Finset α) : Prop where
  mem : D ∈ diamonds G
  edge : e ∈ G
  covers : point D ⊆ e

def bunch (D : Fam α) (e : Finset α) := D ∪ {e}

lemma Host.sub (h : Host G D e) : bunch D e ⊆ G :=
  union_subset (dm.mp h.mem).1 (singleton_subset_iff.mpr h.edge)

lemma Host.out (h : Host G D e) (a : Adm k G) (hk : 2 ≤ k) : e ∉ D := by
  have i := pointInfo a hk h.mem
  exact fun m => i.2 (sh.mpr ⟨i.1.pair,e,m,h.covers⟩)

lemma Host.size (h : Host G D e) (a : Adm k G) (hk : 2 ≤ k) :
    (bunch D e).card = 3 := by
  rw [bunch,card_union_of_disjoint (disjoint_singleton_right.mpr (h.out a hk)),
    card_singleton,(dm.mp h.mem).2.2]

lemma Host.shape (h : Host G D e) (a : Adm k G) (hk : 4 ≤ k) :
    Tight (bunch D e) ∧ V D ∩ e = point D ∧ Disjoint (shadow D) (shadow {e}) := by
  obtain ⟨s,t,c⟩ := dm.mp h.mem
  obtain ⟨i,y⟩ := pointInfo a (by omega) h.mem
  have dis := disjoint_singleton_right.mpr (h.out a (by omega))
  have f := singleT (a.1 _ h.edge)
  have l : point D ⊆ V D ∩ V {e} := subset_inter i.inside (by rw [singleV];exact h.covers)
  obtain ⟨u,_,b⟩ := glue a s (singleton_subset_iff.mpr h.edge) t f dis
    (by rw [c,card_singleton];omega) (i.pair.ge.trans (card_le_card l))
  have eq := (eq_of_subset_of_card_le l (by rw [b,i.pair])).symm
  rw [singleV] at eq
  refine ⟨u,eq,disjoint_left.mpr (fun p m n => ?_)⟩
  obtain ⟨r,j⟩ := mem_powersetCard.mp (shadowFits _ m)
  have v := (mem_powersetCard.mp (shadowFits _ n)).1
  rw [singleV] at v
  have z := subset_inter r v
  rw [eq] at z
  exact y ((eq_of_subset_of_card_le z (by rw [j,i.pair])) ▸ m)

lemma Host.gapCount (h : Host G D e) (a : Adm k G) (hk : 4 ≤ k) :
    (holes (bunch D e)).card = 2 := by
  obtain ⟨s,t,c⟩ := dm.mp h.mem
  obtain ⟨u,_,d⟩ := h.shape a hk
  have v := (branchCount a (shortBranch a s t (.inr c)) s (by omega)).2.1
  have w := holeSize u
  rw [h.size a (by omega),show Nat.choose (3+2) 2 = 10 by decide] at w
  have l : (shadow (bunch D e)).card = 8 := by
    rw [bunch,shadowUnion,card_union_of_disjoint d,singleShadow (a.1 _ h.edge),v,c]
  omega

lemma Host.only (h : Host G D e) (a : Adm k G) (hk : 4 ≤ k)
    (m : B ∈ diamonds (bunch D e)) : B = D := by
  obtain ⟨s,t,c⟩ := dm.mp m
  have cl : Closed (bunch D e) D := by
    intro f i r
    rcases mem_union.mp i with i|i
    · exact i
    rw [mem_singleton] at i
    subst f
    exact (not_disjoint_iff_nonempty_inter.mpr r (h.shape a hk).2.2).elim
  have ne : (D ∩ B).Nonempty := by
    by_contra b
    have d := not_not.mp (mt not_disjoint_iff_nonempty_inter.mp b)
    have v := card_le_card (union_subset (show D ⊆ bunch D e from subset_union_left) s)
    rw [card_union_of_disjoint d,c,(dm.mp h.mem).2.2,h.size a (by omega)] at v
    omega
  obtain ⟨f,i⟩ := ne
  obtain ⟨r,j⟩ := selfMeet a (singleton_subset_iff.mpr ((dm.mp h.mem).1 (mem_inter.mp i).1))
    (singleton_nonempty _)
  have pair := mem_inter.mpr ⟨shadowMono (singleton_subset_iff.mpr (mem_inter.mp i).1) j,
    shadowMono (singleton_subset_iff.mpr (mem_inter.mp i).2) j⟩
  exact eq_of_subset_of_card_le (absorb cl (shortBranch a (s.trans h.sub) t (.inr c)) s ⟨r,pair⟩)
    (by rw [c,(dm.mp h.mem).2.2])

lemma Host.least (h : Host G D e) (a : Adm k G) (hk : 4 ≤ k)
    (m : q ∈ holes (bunch D e)) : Least (bunch D e) q := by
  obtain ⟨v,c,n⟩ := hole.mp m
  refine ⟨(h.shape a hk).1,c,v,fun B s t u => ?_⟩
  have l := card_le_card s
  have r := card_pos.mpr t.1
  have z := h.size a (by omega)
  by_cases eq : B.card = 1
  · obtain ⟨f,rfl⟩ := card_eq_one.mp eq
    rw [singleV] at u
    exact (n (sh.mpr ⟨c,f,singleton_subset_iff.mp s,u⟩)).elim
  by_cases b : B.card = 2
  · have y := h.only a hk (dm.mpr ⟨s,t,b⟩)
    subst B
    have no : q ∉ shadow D := fun l => n (shadowMono s l)
    have g := hole.mpr ⟨u,c,no⟩
    rw [diamondHole a (by omega) h.mem,mem_singleton] at g
    exact (n (sh.mpr ⟨c,e,mem_union_right _ (mem_singleton_self _),g ▸ h.covers⟩)).elim
  exact (eq_of_subset_of_card_le s (by omega)).ge

end
end BES.Small
end
