module
public import BuildStart
@[expose] public section
namespace BES.Construct
open Finset BES.Tree
open scoped Classical
noncomputable section
variable {I J S T U : Shape} {p q : Node} {i j k n m : ℕ}

def Bound (I S : Shape) :=
  S.card+2 ≤ (V S).card ∧ ((V S).card = S.card+2 → Profile I S)

lemma small (h : p ∈ legal I) (s : T ⊆ tile p) (ne : T.Nonempty) :
    Bound (insert p I) T := by
  obtain ⟨a,c,e⟩ := tileFacts h
  have l := card_le_card s
  have r : V T ⊆ room p := (monoV s).trans e.le
  refine ⟨?_,fun _ => .inl ⟨(insert_nonempty _ _).ne_empty,by omega,?_⟩⟩
  · have u := card_pos.mpr ne
    by_cases b : T.card = 1
    · obtain ⟨x,rfl⟩ := card_eq_one.mp b
      have t := a x (s (mem_singleton_self _))
      simp [V,t]
    have eq := eq_of_subset_of_card_le s (by omega)
    subst T
    obtain ⟨v,w,y⟩ := legalInfo h
    rw [e,room,card_union_of_disjoint (Disjoint.mono_left v (kidsDis y).symm),w,bornTwo,c]
  · rw [tkIns]
    exact (ppMono r).trans subset_union_right

lemma mixed (g : Good I) (h : p ∈ legal I) (s : S ⊆ sys I)
    (b : Bound I S) (t : T ⊆ tile p) (ne : T.Nonempty) :
    Bound (insert p I) (S ∪ T) := by
  have sv := (monoV s).trans (facts g).2.2.le
  have d := Disjoint.mono_left sv (kidsDis (legalInfo h).2.2).symm
  have w : V S ∪ born p ⊆ V (S ∪ T) := by
    unfold V; rw [union_biUnion]
    exact union_subset_union Subset.rfl (hasKids t ne)
  have z := card_le_card w
  have c := card_union_of_disjoint (Disjoint.mono_right t (apart h sv))
  have e := card_union_of_disjoint d
  have r := bornTwo p
  have v := card_le_card t
  have a := (tileFacts h).2.1
  obtain ⟨l,u⟩ := b
  refine ⟨by omega,fun eq => ?_⟩
  have te := eq_of_subset_of_card_le t (by omega)
  have ve := eq_of_subset_of_card_le w (by omega)
  have sub : p ⊆ V S := by
    have y : V T ⊆ V S ∪ born p := (monoV (subset_union_right : T ⊆ S ∪ T)).trans ve.ge
    rw [te,(tileFacts h).2.2] at y
    intro x m
    exact (mem_union.mp (y (mem_union_left _ m))).resolve_right
      (fun hx => disjoint_left.mp (kidsDis (legalInfo h).2.2) hx ((legalInfo h).1 m))
  rcases u (by omega) with ⟨nz,_,f⟩|⟨J,j,gj,sj,vj⟩
  · rw [legal,ite_eq_right nz] at h
    exact ((mem_sdiff.mp h).2 (f (mem_powersetCard.mpr ⟨sub,(legalInfo (I:=I) (p:=p)
      (by rw [legal,ite_eq_right nz]; exact h)).2.1⟩))).elim
  rw [vj] at sub
  have hj := down h j sub
  refine .inr ⟨insert p J,insert_subset_insert p j,gj.step hj,?_,?_⟩
  · rw [card_insert_of_notMem (legalInfo hj).2.2]
    omega
  rw [← ve,vj,ptIns]

lemma bound (g : Good I) (s : S ⊆ sys I) (ne : S.Nonempty) : Bound I S := by
  induction g generalizing S with
  | nil =>
    have u : sys ∅ = {base} := by simp [sys]
    rw [u] at s
    obtain ⟨x,m⟩ := ne
    have y := mem_singleton.mp (s m)
    subst x
    have e := Subset.antisymm s (singleton_subset_iff.mpr m)
    subst S
    refine ⟨by simp [V]; decide,fun _ => .inr ⟨∅,Subset.rfl,.nil,by simp,by simp [V,pts,babies]⟩⟩
  | @step J x g h ih =>
    rw [sysIns] at s
    let A := S ∩ sys J
    let B := S \ sys J
    have a : A ⊆ sys J := inter_subset_right
    have b : B ⊆ tile x := fun _ m => (mem_union.mp (s (mem_sdiff.mp m).1)).resolve_left (mem_sdiff.mp m).2
    have eq : S = A ∪ B := by simp [A,B]
    rcases A.eq_empty_or_nonempty with y|u
    · rw [y,empty_union] at eq
      exact small h (eq.le.trans b) ne
    rcases B.eq_empty_or_nonempty with y|v
    · rw [y,union_empty] at eq
      exact ⟨(ih (eq.le.trans a) ne).1,fun l => keep (subset_insert _ _) ((ih (eq.le.trans a) ne).2 l)⟩
    rw [eq]
    exact mixed g h a (ih a u) b v

end
end BES.Construct
end
