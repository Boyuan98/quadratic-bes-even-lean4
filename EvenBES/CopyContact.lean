module
public import GreedyRemove
public import RepeatTight
@[expose] public section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable {E : ι → System}

lemma Board.volume (H : Board ι r k j) (C : Finset ι) :
    vol H.pt C = r*C.card + 2*C.card := by
  simp only [vol,H.ar,sum_const,smul_eq_mul]
  ring

lemma Board.Wide.thin (w : H.Wide M) (s : C ⊆ M) (n : C.Nonempty) (l : C.card ≤ k) :
    vol H.pt C + 2 ≤ 2*C.card + (H.v C).card := by
  rw [H.volume]
  by_cases e : C.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp e
    rw [vOne,H.ar,card_singleton]
    omega
  have y := w C s (by have := card_pos.mpr n;omega) l
  omega

/-- A minimal subfamily attaining equality has size two, since all
    larger minimal equalities are precisely the critical conflicts. -/
lemma Board.Indep.contact (u : H.Indep M) (w : H.Wide M) (s : C ⊆ M)
    (l : C.card ≤ k) (two : 2 ≤ C.card) (e : vol H.pt C + 2 = 2*C.card + (H.v C).card) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ (H.pt x ∩ H.pt y).card = 2 := by
  let A := C.powerset.filter (fun D => 2 ≤ D.card ∧ (H.v D).card = r*D.card+2)
  rw [H.volume] at e
  have m : C ∈ A := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,two,by omega⟩
  obtain ⟨D,t,small⟩ := exists_min_image A card ⟨C,m⟩
  obtain ⟨a,b,c⟩ := mem_filter.mp t
  have d := mem_powerset.mp a
  have dl := (card_le_card d).trans l
  have eq : D.card = 2 := by
    by_contra g
    apply u.noCrit (C:=D) _ (d.trans s)
    refine ⟨by omega,dl,c,?_⟩
    intro S y p
    have i := y.1.trans d
    have j := w S (i.trans s) p ((card_le_card i).trans l)
    by_contra! r
    exact (card_lt_card y).not_ge (small S (mem_filter.mpr
      ⟨mem_powerset.mpr i,p,r.antisymm j⟩))
  obtain ⟨x,y,z,rfl⟩ := card_eq_two.mp eq
  rw [card_pair z,vIns,vOne] at c
  have v := card_union_add_card_inter (H.pt x) (H.pt y)
  rw [H.ar,H.ar] at v
  exact ⟨x,d (by simp),y,d (by simp),z,by omega⟩

lemma Board.Wide.pile (w : H.Wide M) (p : verts E = H.pt)
    (a : ∀ i ∈ M, Valid k 1 k (E i) (H.pay i)) :
    Pile k 1 k M E H.pay := by
  refine ⟨a,fun C s n l => ?_⟩
  rw [p]
  exact w.thin s n l

end
end BES.Greedy
end
