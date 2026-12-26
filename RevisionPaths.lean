module
public import Paper
@[expose] public section
/-!
Endpoints, parity and joins in Sections 8, 10 and 11.
All systems and admissibility statements here are the original project's.
The final four arguments are about actual sets of triples, not just counts.
-/
namespace BES.Revision.Paths
open Finset Six Seven Eight Nine Ten
open scoped Classical
noncomputable section

/-- The fixed odd part r is the second witness j, or the block plus j.
    Every even intermediate size, including the endpoint, is attained. -/
theorem endpoints {m q r : ℕ} (hm : 2 ≤ m)
    (lo : 9 ≤ q) (hi : q ≤ 6*m-1) (odd : q%2=1)
    (o : r%2=1) (size : r ≤ q ∨ r ≤ 11) :
    let s := q+r
    let T := min (12*m) (2*s+8)
    s ≤ 12*m-2 ∧ s ≤ T ∧ T%2=0 ∧
    (∀ n, s ≤ n → n ≤ T → n%2=0 →
      q ≤ n-r ∧ n-r ≤ 12*m-1 ∧ n-r ≤ 4*q+25 ∧ (n-r)%2=1 ∧
      ∃ z : ℕ, n = r+q+2*z) := by
  dsimp only
  refine ⟨by omega,by omega,by omega,?_⟩
  intro n hs ht hn
  refine ⟨by omega,by omega,by omega,by omega,(n-(q+r))/2,?_⟩
  omega

/-- For the two-root case the uncapped length need not be at most K-1. -/
theorem capNeeded :
    23 ≤ (48:ℕ)/2-1 ∧ 48-1 < 2*23+23+8 ∧
    min 48 (2*(23+23)+8)-23 = (25:ℕ) := by decide

theorem twoIdeals {m q : ℕ} (hm : 2 ≤ m) (hi : q ≤ 6*m-1) :
    q+(q+2)-1 ≤ 12*m-1 ∧ (q+(q+2)-1 = 12*m-1 ↔ q=6*m-1) := by omega

theorem sevenLengths {r : ℕ} (odd : r%2=1) (small : r ≤ 11) :
    (r ≤ 5 → 7 ≤ 12-r ∧ (12-r)%2=1 ∧ 12-r ≤ 23) ∧
    (7 ≤ 18-r ∧ (18-r)%2=1 ∧ 18-r ≤ 24-r ∧ (24-r)%2=1 ∧ 24-r ≤ 23) := by
  omega

variable {α : Type} [DecidableEq α] {G L A B C R W : Fam α}
  {p p' : Finset α} {m q r : ℕ}

/-- One argument for the two fixed-offset applications of Lemma 10.2.
    The fixed part contains p. Only the extensions actually used have
    to be edge-disjoint from it. -/
theorem noOverlap (h : Ordinary m G) (hm : 2 ≤ m)
    (lo : 9 ≤ q) (hi : q ≤ 6*m-1) (odd : q%2=1)
    (o : r%2=1) (size : r ≤ q ∨ r ≤ 11) (base : Span G A r) (pa : p ∈ allP A)
    (f : ℕ → Fam α) (grow : Monotone f)
    (path : ∀ i, q ≤ i → i ≤ reach m q → i%2=1 → i+r ≤ 12*m →
      Span G (f i) i ∧ p ∈ allP (f i) ∧ Disjoint A (f i)) : False := by
  obtain ⟨bound,_,_,steps⟩ := endpoints hm lo hi odd o size
  let U := fun n => A ∪ f (n-r)
  have mono : Monotone U :=
    fun _ _ e => union_subset_union Subset.rfl (grow (Nat.sub_le_sub_right e r))
  apply noRun (i:=q+r) h (by omega) (by omega) (by omega) U mono
  intro n s k two even
  obtain ⟨a,b,c,d,_⟩ := steps n s (le_min k two) even
  have len : n-r ≤ reach m q := by rw [reach,ite_eq_right (by omega)];exact le_min b c
  obtain ⟨z,pz,dis⟩ := path (n-r) a len d (by omega)
  have j := base.join z dis pa pz
  rwa [Nat.add_sub_of_le (show r ≤ n by omega)] at j

/-- The special case with two size-seven requests only needs four specified
    extensions. They need not be disjoint from their own smaller versions. -/
theorem twoSevens {X Y U V : Fam α} (h : Ordinary m G) (hm : 2 ≤ m)
    (x : Span G X 11) (y : Span G Y 13) (u : Span G U 17) (v : Span G V 19)
    (px : p ∈ allP X) (py : p ∈ allP Y) (xu : X ⊆ U) (yv : Y ⊆ V)
    (duv : Disjoint U V) : False :=
  noPairRun h hm (x.join y (Disjoint.mono xu yv duv) px py)
    (u.join v duv (allMono xu px) (allMono yv py)) (union_subset_union xu yv)

/-- Either gap can be in the block, and the five-edge request can be
    on either gap. There is no p ≠ p' requirement. -/
theorem simpleFive (h : Adm 12 G) (a : Box G A 4) (t : Box G R 3)
    (w : Box G W 5) (pa : p ∈ allP A) (pt : p ∈ allP R)
    (pt' : p' ∈ allP R) (pw : p' ∈ allP W)
    (ar : Disjoint A R) (aw : Disjoint A W) (rw : Disjoint R W) : False := by
  have u := (spanBox a).join (spanBox t) ar pa pt
  have v := u.join (spanBox w) (disjoint_union_left.mpr ⟨aw,rw⟩)
    (allMono subset_union_right pt') pw
  exact lt_irrefl _ (v.force h le_rfl).2

/-- Two four-edge contacts suffice. Neither contact pair is excluded
    from the set of long pairs. The project theorem longLimit builds
    both the 24-edge and the 36-edge subfamilies. -/
theorem sharedContact (h : Residual 12 m G) (hm : 2 ≤ m)
    (b : Box G B 6) (a : Box G A 4) (c : Box G C 4)
    (pb : p ∈ allP B) (pa : p ∈ allP A) (qb : p' ∈ allP B) (qc : p' ∈ allP C)
    (ba : Disjoint B A) (bc : Disjoint B C) (ac : Disjoint A C)
    (sub : L ⊆ G) (bl : Disjoint B L) (al : Disjoint A L) (cl : Disjoint C L) :
    cnt (allP B) (Long L) ≤ 3 := by
  have u := (spanBox b).join (spanBox a) ba pb pa
  have v := u.join (spanBox c) (disjoint_union_left.mpr ⟨bc,ac⟩)
    (allMono subset_union_left qb) qc
  exact longLimit (n:=2) h hm b le_rfl sub v (subset_union_left.trans subset_union_left)
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨bl,al⟩,cl⟩) rfl

end
end BES.Revision.Paths
end
