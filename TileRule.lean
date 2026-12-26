module
public import TileData
public import TileLocal
@[expose] public section
namespace BES.Tile
open Finset Block Seeds
variable {k : ℕ} {S T A B E : System} {p X e : Finset ℕ}
section
variable {d : Step} {t : Table}

structure Sound (t : Table) (k : ℕ) : Prop where
  edges : Triple t.edges
  sparse : Sparse t.edges
  two : ∀ S ⊆ t.edges, Tight S → S.card = 2 → V S ∈ t.two
  three : ∀ S ⊆ t.edges, Tight S → S.card = 3 → V S ∈ t.three
  four : ∀ S ⊆ t.edges, Tight S → S.card = 4 → V S ∈ t.four
  avoid : ∀ S ⊆ t.edges, Tight S → S.card ≠ k

lemma okSpec (h : t.ok k d = true) :
    Diamond.Add t.edges ∅ d.new d.ends d.fresh ∧
    (∀ v ∈ (if k = 4 then t.two else t.four), ¬ d.ends ⊆ v) := by
  unfold Table.ok at h
  obtain ⟨u,x,s,y,q⟩ := of_decide_eq_true h
  have no : d.u ∉ d.fresh := disjoint_left.mp y (s (mem_insert_self _ _))
  have no' : d.v ∉ d.fresh := disjoint_left.mp y (s (mem_insert_of_mem (mem_singleton_self _)))
  have c : d.fresh.card = 2 := card_pair x
  have z : insert d.u d.fresh ≠ insert d.v d.fresh := by
    intro e
    have b : d.u ∈ insert d.v d.fresh := e ▸ mem_insert_self _ _
    exact no ((mem_insert.mp b).resolve_left u)
  refine ⟨⟨card_pair z,?_,card_pair u,s,notMem_empty _,c,y,?_,?_⟩,q⟩
  · intro e m
    simp only [Step.new,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl <;> simp [no,no',c]
  · rw [Step.new,twoV]
    ext i
    simp only [Step.ends,mem_union,mem_insert,mem_singleton]
    tauto
  · intro e m
    simp only [Step.new,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl <;> exact subset_insert _ _

lemma initial (hk : k = 4 ∨ k = 6) : Sound root k := by
  have l : ∀ S ⊆ root.edges, S.card ≤ 1 :=
    fun _ h => (card_le_card h).trans (card_singleton _).le
  have g : Triple root.edges := by simp [root,Triple]
  refine ⟨g,?_,fun S s _ => ?_,fun S s _ => ?_,fun S s _ => ?_,fun S s _ => ?_⟩
  · intro S s n
    have z := l S s
    have y := card_pos.mpr n
    obtain ⟨e,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    rw [singleV,card_singleton,g _ (singleton_subset_iff.mp s)]
  all_goals have := l S s;omega

def Record (t : Table) (k : ℕ) (S : System) :=
  (S.card = 2 → V S ∈ t.two) ∧ (S.card = 3 → V S ∈ t.three) ∧
  (S.card = 4 → V S ∈ t.four) ∧ S.card ≠ k

lemma Sound.log (v : Sound t k) (hk : k = 4 ∨ k = 6) (h : t.ok k d = true)
    (s : S ⊆ (t.add d).edges) (i : Tight S) : Record (t.add d) k S := by
  obtain ⟨b,c⟩ := okSpec h
  have es : S ⊆ t.edges ∪ d.new := s
  by_cases x : S ⊆ t.edges
  · exact ⟨fun l => mem_insert_of_mem (v.two _ x i l),fun l => mem_union_left _ (v.three _ x i l),
      fun l => mem_union_left _ (v.four _ x i l),v.avoid _ x i⟩
  by_cases y : S ⊆ d.new
  · have l := (card_le_card y).trans b.size.le
    refine ⟨fun z => ?_,by omega,by omega,by omega⟩
    have r := eq_of_subset_of_card_le y (b.size.le.trans z.ge)
    rw [r,b.support]
    exact mem_insert_self _ _
  obtain ⟨A,u,f,j,r,w⟩ := splitStep v.sparse b es x y i
  have pos := card_pos.mpr f.1
  refine ⟨by omega,fun m => ?_,fun m => ?_,fun n => ?_⟩
  · rw [w]
    exact mem_union_right _ (mem_image.mpr ⟨V A,mem_filter.mpr ⟨sizeOne u (by omega),r⟩,rfl⟩)
  · rw [w]
    exact mem_union_right _ (mem_image.mpr ⟨V A,mem_filter.mpr ⟨v.two _ u f (by omega),r⟩,rfl⟩)
  apply c (V A) _ r
  split
  · exact v.two _ u f (by omega)
  exact v.four _ u f (by omega)

lemma Sound.step (v : Sound t k) (hk : k = 4 ∨ k = 6) (h : t.ok k d = true) :
    Sound (t.add d) k := by
  have b := (okSpec h).1
  refine ⟨?_,sparseStep v.sparse b,fun _ s i => (v.log hk h s i).1,
    fun _ s i => (v.log hk h s i).2.1,fun _ s i => (v.log hk h s i).2.2.1,
    fun _ s i => (v.log hk h s i).2.2.2⟩
  intro e m
  rcases mem_union.mp m with z|z
  · exact v.edges _ z
  exact b.tr _ z

end
end BES.Tile
end
