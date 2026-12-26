module
public import CopyContact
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

lemma Board.Indep.inside (u : H.Indep M) (w : H.Wide M) (p : verts E = H.pt)
    (a : ∀ i ∈ M, Valid k 1 k (E i) (H.pay i)) (hk : 2 ≤ k)
    {S : System} (s : S ⊆ M.biUnion E) (t : Tight S) (l : S.card ≤ k) :
    ∃ i ∈ M, S ⊆ E i := by
  obtain ⟨C,d,A,n,z,e,_,parts,eq,keep⟩ := ((w.pile p a).localize hk s t.1 l).2 t
  by_cases g : C.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp g
    rw [singleton_biUnion] at e
    rw [e]
    exact ⟨i,d (mem_singleton_self _),(parts i (mem_singleton_self _)).1⟩
  have two : 2 ≤ C.card := by have := card_pos.mpr n; omega
  rw [p] at eq keep
  obtain ⟨x,hx,y,hy,ne,meet⟩ := u.contact w d (z.trans l) two eq
  have paid : ∀ i ∈ C, ∀ m ∈ C, i ≠ m → (H.pt i ∩ H.pt m).card = 2 →
      H.pt i ∩ H.pt m ∈ H.pay i := by
    intro i b m c q r
    have sub : H.pt i ∩ H.pt m ⊆ H.pt i ∩ (C.erase i).biUnion H.pt :=
      inter_subset_inter Subset.rfl
        (fun _ y => mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨Ne.symm q,c⟩,y⟩)
    obtain ⟨s,t,l⟩ := parts i b
    exact (a _ (d b)).paid _ s t l l (mem_powersetCard.mpr ⟨sub.trans (keep i b),r⟩)
  have left := paid x hx y hy ne meet
  have right := paid y hy x hx ne.symm (by rwa [inter_comm])
  rw [inter_comm] at right
  exact (disjoint_left.mp (u x (d hx)).1 left
    (paidMem (mem_erase.mpr ⟨ne.symm,d hy⟩) right)).elim

lemma Board.Indep.merge (u : H.Indep M) (w : H.Wide M) (p : verts E = H.pt)
    (a : ∀ i ∈ M, Valid k 1 k (E i) (H.pay i)) (hk : 2 ≤ k)
    (v : ∀ i ∈ M, Adm k (E i)) : Adm k (M.biUnion E) := by
  refine ⟨?_,fun S s n l => ?_⟩
  · intro e h
    obtain ⟨i,y,z⟩ := mem_biUnion.mp h
    exact (v i y).1 e z
  have lo := ((w.pile p a).localize hk s n l).1
  refine ⟨lo,fun e => ?_⟩
  by_contra! h
  obtain ⟨i,y,z⟩ := u.inside w p a hk s ⟨n,by omega⟩ l
  exact h.not_ge (((v i y).2 S z n l).2 e)

end
end BES.Greedy
end
