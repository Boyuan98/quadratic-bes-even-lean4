module
public import SevenPartition
@[expose] public section
namespace BES.Seven
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k : ℕ}

variable {I J : Finset (Fam α)}
lemma attach (a : Clean G) (b : Box G B i) (h : ∀ D ∈ I, Dia G D ∧ Disjoint B D ∧
    ∃ p ∈ allP B, p ∈ allP D) (l : i+2*I.card ≤ 11) :
    Box G (B ∪ I.biUnion id) (i+2*I.card) := by
  induction I using Finset.induction_on with
  | empty => simpa using b
  | @insert X I n ih =>
    rw [card_insert_of_notMem n] at l
    have g : ∀ D ∈ I, Dia G D ∧ Disjoint B D ∧ ∃ p ∈ allP B, p ∈ allP D :=
      fun D m => h D (mem_insert_of_mem m)
    have v := ih g (by omega)
    obtain ⟨x,d,p,u,w⟩ := h X (mem_insert_self _ _)
    have dis : Disjoint (B ∪ I.biUnion id) X := by
      apply disjoint_union_left.mpr
      refine ⟨d,disjoint_left.mpr ?_⟩
      intro e m y
      obtain ⟨D,k,r⟩ := mem_biUnion.mp m
      exact disjoint_left.mp (apart a.a (g D k).1.1 x.1 (by rintro rfl;exact n k)) r y
    have z := (Box.add a.a v (diaBox a x) dis (by omega) (allMono subset_union_left u) w).1
    rw [card_insert_of_notMem n,biUnion_insert,id_eq,union_comm X,← union_assoc,
      show i + 2 * (I.card+1) = i+2*I.card+2 by omega]
    exact z

theorem selection (a : Clean G) (r : Root G R) (h : ∀ D ∈ I, First G R D)
    (g : ∀ X ∈ J, Dia G X ∧ ∃ D ∈ I, ∃ p ∈ gaps X, p ∈ locks (R ∪ D))
    (l : I.card + J.card ≤ 5) :
    Box G (R ∪ I.biUnion id ∪ J.biUnion id) (1+2*(I.card+J.card)) := by
  have ne : ∀ D, Dia G D → R ≠ D := by
    intro D d e
    have := r.2
    have := d.2
    subst D
    omega
  have b : Box G R 1 := ⟨r.1.sub,(compBound a r.1).2.2.1,r.2⟩
  have v : Box G (R ∪ I.biUnion id) (1+2*I.card) := by
    apply attach a b _ (by omega)
    intro D m
    obtain ⟨_,d,p,y,z⟩ := h D m
    exact ⟨d,apart a.a r.1 d.1 (ne D d),p,(mem_filter.mp z).1,(mem_sdiff.mp y).1⟩
  rw [show 1+2*(I.card+J.card) = 1+2*I.card+2*J.card by omega]
  apply attach a v _ (by omega)
  intro X m
  obtain ⟨x,D,k,p,y,z⟩ := g X m
  have s : Second G R X := ⟨x,D,h D k,p,y,z⟩
  have inc : D ⊆ I.biUnion id := fun _ i => mem_biUnion.mpr ⟨D,k,i⟩
  refine ⟨x,disjoint_union_left.mpr ⟨apart a.a r.1 x.1 (ne X x),disjoint_left.mpr ?_⟩,
    p,allMono (union_subset subset_union_left (inc.trans subset_union_right)) (lock z),(mem_sdiff.mp y).1⟩
  intro e u w
  obtain ⟨Y,j,o⟩ := mem_biUnion.mp u
  exact disjoint_left.mp (apart a.a (h Y j).2.1.1 x.1 (by rintro rfl;exact notBoth a (h _ j) s)) o w

end
end BES.Seven
end
