module
public import GreedyGeometry
@[expose] public section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}

lemma Board.Fresh.unique (h : H.Fresh S C x) (c : H.Crit C) (m : x ∈ S) (v : x ∈ C)
    (lin : H.Linear S) (d : H.Crit D) (sub : D ⊆ S ∪ C) (out : ¬ D ⊆ S) :
    D = C := by
  have t : D \ S ⊆ C.erase x := by
    intro y u
    obtain ⟨w,n⟩ := mem_sdiff.mp u
    exact mem_erase.mpr ⟨fun e => n (e.symm ▸ m),(mem_union.mp (sub w)).resolve_left n⟩
  have b := sdiff_nonempty.mpr out
  have j : D ∩ S ⊂ D := ⟨inter_subset_left,fun w => out (w.trans inter_subset_right)⟩
  have e : D \ (D ∩ S) = D \ S := by ext; simp
  have a : 1 ≤ (D ∩ S).card := by
    by_contra g
    have z : D ∩ S = ∅ := card_eq_zero.mp (by omega)
    rw [z,sdiff_empty] at e
    have w : D ⊂ C := ⟨(e.le.trans t).trans (erase_subset _ _),
      fun u => notMem_erase x C (t (e.le (u v)))⟩
    have := c.proper _ w (by have := d.low;omega)
    rw [d.eq] at this
    omega
  have y : H.v (D \ S) \ H.pt x ⊆ H.v D \ H.v (D ∩ S) := by
    intro i u
    obtain ⟨i₁,i₂⟩ := mem_sdiff.mp u
    exact mem_sdiff.mpr ⟨vMono sdiff_subset i₁,
      fun r' => disjoint_left.mp h (mem_sdiff.mpr ⟨vMono (t.trans (erase_subset _ _)) i₁,i₂⟩)
        (vMono inter_subset_right r')⟩
  obtain ⟨z,b'⟩ := c.essential v t b
  have l := card_le_card y
  have one : (D ∩ S).card = 1 := by
    by_contra w
    have := d.grow j (by omega)
    rw [e] at this
    omega
  obtain ⟨u,eq⟩ := card_eq_one.mp one
  obtain ⟨du,su⟩ := mem_inter.mp (show u ∈ D ∩ S by rw [eq];simp)
  have f : D.erase u = D \ S := by rw [eq,sdiff_singleton_eq_erase] at e; exact e
  have cut := d.cut du
  rw [f] at cut
  rw [eq,vOne] at l y
  have back := (eq_of_subset_of_card_le y (by omega)).ge
  have full := b' (by omega)
  have same : u = x := by
    by_contra n
    have sub' : H.pt x ∩ H.v (C.erase x) ⊆ H.pt x ∩ H.pt u := by
      rw [← full]
      intro i h'
      obtain ⟨p,q⟩ := mem_inter.mp h'
      refine mem_inter.mpr ⟨p,?_⟩
      by_contra z'
      exact (mem_sdiff.mp (back (mem_sdiff.mpr ⟨vMono sdiff_subset q,z'⟩))).2 p
    have := (c.touch v).trans (card_le_card sub')
    have := lin x m u su (Ne.symm n)
    omega
  subst u
  exact (insert_erase du).symm.trans ((congrArg (insert x) (f.trans full)).trans (insert_erase v))

lemma Board.Fresh.linear (h : H.Fresh S C x) (c : H.Crit C) (m : x ∈ S) (v : x ∈ C)
    (lin : H.Linear S) : H.Linear (S ∪ C) := by
  have one : ∀ i ∈ C, i ∉ S → ∀ j ∈ S, (H.pt i ∩ H.pt j).card ≤ 2 := by
    intro i u n j w
    have t := h.one (y:=i) c v (mem_erase.mpr ⟨fun e => n (e.symm ▸ m),u⟩)
    exact (card_le_card (inter_subset_inter Subset.rfl (vMem w))).trans (by omega)
  intro i a y b ne
  by_cases u : i ∈ S
  · by_cases t : y ∈ S
    · exact lin _ u _ t ne
    rw [inter_comm]
    exact one _ ((mem_union.mp b).resolve_left t) t _ u
  have g := (mem_union.mp a).resolve_left u
  rcases mem_union.mp b with w|w
  · exact one _ g u _ w
  exact (c.pair g w ne).trans (by decide)

lemma Board.Fresh.noOther (h : H.Fresh S C x) (c : H.Crit C) (m : x ∈ S) (v : x ∈ C)
    (lin : H.Linear S) (d : H.Crit D) (sub : D ⊆ S ∪ C) (fC : f ∈ C.erase x)
    (fd : f ∈ D) : D = C := h.unique c m v lin d sub
  (fun e => disjoint_left.mp (h.sep c v) fC (e fd))

end
end BES.Greedy
end
