module
public import NineAccount
public import Seeds
@[expose] public section
namespace BES.Nine
open Finset Block Incidence Six LinkCount External
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q : Finset α}
variable {d m i j k n : ℕ} {b u : Pack α} {I E : Finset (Pack α)}
variable {c r l : ℝ}

open Filter Topology
-- Packing in the parent project is stated on natural-number labels.
-- Transport the entire finite system, including the admissibility test.
def label (n : ℕ) : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
def edge (n : ℕ) : Finset (Fin n) ↪ Finset ℕ :=
  ⟨Finset.map (label n),Finset.map_injective _⟩

lemma labels (F : Fam (Fin n)) : V (F.map (edge n)) = (V F).map (label n) := by
  ext x
  constructor
  · intro m
    obtain ⟨e,h,w⟩ := mem_biUnion.mp m
    obtain ⟨f,j,rfl⟩ := mem_map.mp h
    obtain ⟨y,v,rfl⟩ := mem_map.mp (show x ∈ f.map (label n) from w)
    exact mem_map.mpr ⟨_,edgeV j v,rfl⟩
  intro m
  obtain ⟨y,u,rfl⟩ := mem_map.mp m
  obtain ⟨e,h,w⟩ := mem_biUnion.mp u
  exact mem_biUnion.mpr ⟨_,mem_map.mpr ⟨_,h,rfl⟩,
    (show label n y ∈ e.map (label n) from mem_map.mpr ⟨_,w,rfl⟩)⟩

lemma relabel {F : Fam (Fin n)} (a : Adm k F) : Adm k (F.map (edge n)) := by
  constructor
  · intro e h
    obtain ⟨f,j,rfl⟩ := mem_map.mp h
    change (f.map (label n)).card = 3
    rw [card_map,a.1 _ j]
  intro S s ne l
  let T := F.filter (fun e => edge n e ∈ S)
  have eq : T.map (edge n) = S := by
    ext y
    constructor
    · intro m
      obtain ⟨e,h,rfl⟩ := mem_map.mp m
      exact (mem_filter.mp h).2
    intro m
    obtain ⟨e,h,rfl⟩ := mem_map.mp (s m)
    exact mem_map.mpr ⟨_,mem_filter.mpr ⟨h,m⟩,rfl⟩
  rw [← eq,card_map] at l
  rw [← eq,labels,card_map,card_map]
  have p := card_pos.mpr ne
  rw [← eq,card_map] at p
  exact a.2 T (filter_subset _ _) (card_pos.mp p) l

theorem upper91 (v : Params d m c r l) (input : Input ℕ d m c r l) :
    limsup (admDensity (d*m)) atTop ≤ 1/(2*c) := by
  apply finiteUpper v.pos
  intro n F a
  have e := theorem91 v input (relabel a)
  rw [card_map] at e
  apply e.trans
  have i := card_le_card (show pairs (F.map (edge n)) (d*m) ⊆ allP (F.map (edge n)) from filter_subset _ _)
  rw [allP,card_powersetCard,labels,card_map] at i
  have y := card_le_card (subset_univ (V F))
  rw [card_univ,Fintype.card_fin] at y
  exact_mod_cast i.trans (Nat.choose_le_choose _ y)

theorem limit91 (v : Params d m c r l) (input : Input ℕ d m c r l)
    (red : Reduction (d*m)) :
    ∃ π : ℝ, Tendsto (density (d*m)) atTop (𝓝 π) ∧ π ≤ 1/(2*c) :=
  ⟨_,red,upper91 v input⟩

-- Exact hypotheses of Claim 9.2. The implications are simultaneously
-- available even when only a subcollection is used for a forbidden sum.
theorem claim92 (o : Outside k d H B R) (P : Fam α) (W : Finset α → Fam α)
    (onp : ∀ p ∈ P, OnPair B R p (W p)) (lt : ∀ p ∈ P, (W p).card < d) :
    (∀ p ∈ P, V (W p) ∩ V B = p ∧ (V (W p) \ V B).card = (W p).card) ∧
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → (W p).card + (W q).card ≤ d → Disjoint (W p) (W q)) ∧
    (∀ Q ⊆ P, ∑ p ∈ Q, (W p).card ≠ d) :=
  ⟨fun p h => External.interface o (onp p h) (lt p h),
    fun p h q y => External.disjoint o (onp p h) (onp q y),
    fun Q s => External.claim92 o Q W (fun p h => onp p (s h)) (fun p h => lt p (s h))⟩

end
end BES.Nine
end
