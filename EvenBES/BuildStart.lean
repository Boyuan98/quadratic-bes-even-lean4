module
public import TreeStage
@[expose] public section
namespace BES.Construct
open Finset BES.Tree
open scoped Classical
noncomputable section
variable {I J S T U : Shape} {p q : Node} {i j k n m : ℕ}

def tile (p : Node) : Shape := p.image (fun x => insert x (born p))
def sys (I : Shape) : Shape := {base} ∪ I.biUnion tile

lemma sysIns : sys (insert p I) = sys I ∪ tile p := by
  simp [sys,union_comm,union_left_comm]

lemma tileFacts (h : p ∈ legal I) :
    Triple (tile p) ∧ (tile p).card = 2 ∧ V (tile p) = room p := by
  obtain ⟨s,c,n⟩ := legalInfo h
  have d : ∀ x ∈ p, x ∉ born p := fun _ m b => disjoint_left.mp (kidsDis n) b (s m)
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨x,m,rfl⟩ := mem_image.mp he
    rw [card_insert_of_notMem (d _ m),bornTwo]
  · unfold tile
    rw [card_image_of_injOn,c]
    intro x u y _ e
    exact (mem_insert.mp (show x ∈ insert y (born p) from by change insert x (born p) = insert y (born p) at e;rw [← e];exact mem_insert_self _ _)).resolve_right (d x u)
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < p.card by omega)
    ext x
    simp only [V,tile,mem_biUnion,mem_image,id_eq,room,mem_union]
    constructor
    · rintro ⟨_,⟨y,m,rfl⟩,t⟩
      rcases mem_insert.mp t with rfl|b
      · exact .inl m
      exact .inr b
    rintro (u|b)
    · exact ⟨_,⟨x,u,rfl⟩,mem_insert_self _ _⟩
    exact ⟨_,⟨a,ha,rfl⟩,mem_insert_of_mem b⟩

lemma hasKids (s : T ⊆ tile p) (ne : T.Nonempty) : born p ⊆ V T := by
  obtain ⟨e,u⟩ := ne
  obtain ⟨x,_,rfl⟩ := mem_image.mp (s u)
  exact fun _ v => mem_biUnion.mpr ⟨_,u,mem_insert_of_mem v⟩

lemma apart (h : p ∈ legal I) (s : V S ⊆ pts I) : Disjoint S (tile p) := by
  apply disjoint_left.mpr
  intro e u v
  obtain ⟨x,_,rfl⟩ := mem_image.mp v
  obtain ⟨a,m⟩ := card_pos.mp (show 0 < (born p).card by rw [bornTwo]; decide)
  exact disjoint_left.mp (kidsDis (legalInfo h).2.2) m (s (mem_biUnion.mpr ⟨_,u,mem_insert_of_mem m⟩))

lemma facts (g : Good I) :
    Triple (sys I) ∧ (sys I).card = 2*I.card+1 ∧ V (sys I) = pts I := by
  induction g with
  | nil =>
    have b : base.card = 3 := by decide
    simp [sys,Triple,V,pts,babies,b]
  | @step J x _ h ih =>
    obtain ⟨a,c,e⟩ := tileFacts h
    rw [sysIns]
    refine ⟨fun _ m => (mem_union.mp m).elim (ih.1 _) (a _),?_,?_⟩
    · rw [card_union_of_disjoint (apart h ih.2.2.le),ih.2.1,c,
        card_insert_of_notMem (legalInfo h).2.2]
      omega
    · rw [show V (sys J ∪ tile x) = V (sys J) ∪ V (tile x) by unfold V;rw [union_biUnion],
        ih.2.2,e,room,← union_assoc,union_eq_left.mpr (legalInfo h).1,ptIns]

def Profile (I S : Shape) :=
  (I ≠ ∅ ∧ S.card ≤ 2 ∧ pp (V S) ⊆ taken I) ∨
    ∃ J ⊆ I, Good J ∧ S.card = 2*J.card+1 ∧ V S = pts J

lemma keep (u : I ⊆ J) (h : Profile I S) : Profile J S := by
  rcases h with ⟨a,b,c⟩ | ⟨K,s,g,c,e⟩
  · exact .inl ⟨((nonempty_iff_ne_empty.mpr a).mono u).ne_empty,b,c.trans (tkMono u)⟩
  exact .inr ⟨K,s.trans u,g,c,e⟩

end
end BES.Construct
end
