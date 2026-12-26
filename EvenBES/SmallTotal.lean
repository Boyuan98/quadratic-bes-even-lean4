module
public import SmallShare
@[expose] public section
namespace BES.Small
open Finset Block Incidence GlobalCount
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α] {k n t i j : ℕ}
  {G B C D E A S T X Y R W : Fam α} {e f g p q z : Finset α}
  {I J : Finset (Fam α)}

lemma marked (s : T ⊆ G) (t : Tight T) (c : T.card ≤ n) (p : q ⊆ V T) (v : q.card = 2) :
    q ∈ pairs G n := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨p.trans (monoV s),v⟩,_,c,v,T,s,t,rfl,p⟩

lemma shadowMarked (a : Adm k G) (hk : 2 ≤ k) : shadow G ⊆ pairs G (k/2) := by
  intro q m
  obtain ⟨b,e,w,u⟩ := sh.mp m
  exact marked (singleton_subset_iff.mpr w) (singleT (a.1 e w)) (by rw [card_singleton];omega)
    (by rwa [singleV]) b

lemma slotsMarked (a : Adm k G) (m : D ∈ linked G) :
    slots k G D ⊆ pairs G (k/2) := by
  unfold slots
  split
  · next v =>
      subst k
      have h := hasHome m
      intro q n
      have y := h.least a (by decide) n
      exact marked h.sub y.tight (h.size a (by decide)).le y.inside y.pair
  exact empty_subset _

lemma totalUsed (a : Adm k G) :
    (∑ D ∈ linked G, used k G D) ≤ ∑ q ∈ pairs G (k/2), spare k G q := by
  have dis : (linked G : Set (Fam α)).PairwiseDisjoint (slots k G) := by
    intro D d E y ne
    change Disjoint (slots k G D) (slots k G E)
    by_cases h : k = 6
    · subst k
      simp only [slots,↓reduceIte]
      exact disjoint_left.mpr fun _ m n => ne ((hasHome d).uniqueGap a (hasHome y) m n)
    simp [slots,h]
  unfold used
  rw [← sum_biUnion dis]
  exact sum_le_sum_of_subset (biUnion_subset.mpr (fun _ m => slotsMarked a m))

lemma directSum (a : Adm k G) (hk : 4 ≤ k) :
    (∑ D ∈ diamonds G \ linked G, due k G D) =
      ∑ q ∈ pairs G (k/2) \ shadow G, assign k G q := by
  have sub : ∀ D ∈ diamonds G \ linked G, point D ∈ pairs G (k/2) \ shadow G := by
    intro D i
    obtain ⟨m,o⟩ := mem_sdiff.mp i
    obtain ⟨s,t,c⟩ := dm.mp m
    have p := (pointInfo a (by omega) m).1
    exact mem_sdiff.mpr ⟨marked s t (by omega) p.inside p.pair,fun r => o (mem_filter.mpr ⟨m,r⟩)⟩
  rw [← sum_fiberwise_of_maps_to sub]
  refine sum_congr rfl fun q i => ?_
  have o := (mem_sdiff.mp i).2
  rw [assign,ite_eq_right o]
  have eq : ((diamonds G \ linked G).filter fun D => point D = q) = fiber G q := by
    ext D
    rw [mem_filter,mem_sdiff,fb]
    refine ⟨fun ⟨⟨h,_⟩,t⟩ => ⟨h,t⟩,fun ⟨h,t⟩ => ⟨⟨h,fun u => o ?_⟩,t⟩⟩
    rw [← t]
    exact (mem_filter.mp u).2
  rw [eq]

lemma totalBudget (a : Adm k G) (hk : k = 4 ∨ k = 6) :
    (∑ q ∈ shadow G, front k G q) + (∑ D ∈ diamonds G, due k G D) ≤
      unit k * (pairs G (k/2)).card + ∑ e ∈ G, allowance k G e := by
  have l : ∀ D ∈ linked G, due k G D ≤ used k G D + deficit k G D :=
    fun _ _ => by unfold deficit;omega
  have h := sum_le_sum l
  rw [sum_add_distrib] at h
  have w := totalDeficit a hk
  have y := totalUsed a
  have e := sum_sdiff (f:=due k G) (show linked G ⊆ diamonds G from filter_subset _ _)
  rw [directSum a (by omega)] at e
  have u := sum_sdiff (f:=assign k G) (shadowMarked a (by omega))
  have c : ∀ q ∈ shadow G, assign k G q = front k G q := fun _ m => ite_eq_left m
  have uc : (∑ q ∈ shadow G, assign k G q) = ∑ q ∈ shadow G, front k G q := sum_congr rfl c
  rw [uc] at u
  have x : ∀ q ∈ pairs G (k/2), assign k G q + spare k G q = unit k :=
    fun q _ => Nat.add_sub_of_le (assignLe a hk q)
  have z := sum_congr rfl x
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm] at z
  omega

end
end BES.Small
end
