module
public import RevisionLate
@[expose] public section
/-!
The hypotheses on weights and blocks in Lemma 8.3 are satisfied
by the actual assignment, including the extra request at a shared root.
The argument marks the exact sets of unfilled paid requests.
-/
namespace BES.Revision.Sparse
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open BES.Tree BES.Ten BES.Ten.Model
open BES.Revision.Return
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y H M P L : Fam α}
  {p q r : Finset α} {i j n m b : ℕ} {C E : Finset (Fam α)} {Ξ : Finset (Model m L)}


-- The proof excludes a coincidence even if a gap lies in both
-- a four-edge block and a six-edge block.
theorem noFiveOnEither (f : Frame G M L C E) (s : Box L S 3)
    (y : p ∈ locks S) (z : Long L p) (u : q ∈ locks S) : ¬ inside C q := by
  rintro ⟨A,x,v⟩
  obtain ⟨W,g,k,_⟩ := z
  have d : Disjoint S W := by
    by_contra n
    have := card_le_card (forced f.clean.a g s k (lock y) (by decide) (fun o => n o.symm))
    rw [g.c,s.c] at this
    omega
  exact Paths.simpleFive f.a (f.aa x) (liftBox s f.ll) (liftBox g f.ll)
    v (lock u) (lock y) (lock k) (f.al x s.sub) (f.al x g.sub) d

theorem bothGaps (f : Frame G M L C E) : Guard L C E :=
  fun _ s _ y z _ u g => noFiveOnEither f s y z u g.1

theorem clearBlock (a : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E)
    (c : coherent Ξ) (e : Ξ.card = (prim L).card) (x : Box G B b) (l : b=4 ∨ b=6)
    (d : Disjoint B L) (u : p ∈ allP B) (z : additional Ξ p) :
    clearOf L B (paidFive Ξ) := by
  have h := restrictOrd (weaken a) f.ll
  obtain ⟨i,g,t⟩ := latePath f.clean h hm z
  have aux : ∀ q ∈ allP B, q ≠ p → ∀ j, j%2=1 → j ≤ 5 → Witness L q j → False := by
    intro q v n j o k y
    obtain ⟨T,r,m⟩ := getBox y
    exact atBlock a hm t g f.ll x d u l (liftBox r f.ll) (Disjoint.mono_right r.sub d)
      o k v m (.inl n.symm)
  intro q v
  refine ⟨fun y => aux q v ?_ 1 rfl (by decide) y,fun y => aux q v ?_ 3 rfl (by decide)
    (y.1.1.wit (lock y.1.2)),fun y => aux q v ?_ 5 rfl (by decide) (Return.bothOfLong
      (fiveIsLong f.clean h hm y)).1⟩
  · rintro rfl;exact z.1 (nr.mpr (.inl y))
  · rintro rfl;exact lateNotGap f.clean h hm c e z y
  rintro rfl;exact lateNotFive f.clean h hm c z y

theorem fourQuiet (a : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E)
    (c : coherent Ξ) (e : Ξ.card = (prim L).card)
    (x : A ∈ C) (u : p ∈ allP A) (z : additional Ξ p) : Quiet A L E := by
  have h := restrictOrd (weaken a) f.ll
  obtain ⟨i,g,t⟩ := latePath f.clean h hm z
  have d := f.al x (Subset.rfl : L ⊆ L)
  rintro q y (j|⟨B,b,j⟩)
  · exact (clearBlock a hm f c e (f.aa x) (.inl rfl) d u z q y).1 j
  obtain ⟨T,r,k⟩ := getBox j
  exact atBlock a hm t g f.ll (f.aa x) d u (.inl rfl) (liftBox r (f.six.block _ b).sub)
    (Disjoint.mono_right r.sub (f.ab x b)) rfl (by decide) y k
    (.inr (Disjoint.mono_left r.sub (f.bl b Subset.rfl)))

lemma offGap (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (c : coherent Ξ) (e : Ξ.card = (prim L).card) (n : p ∉ near L) (g : ¬ Gap L p) :
    weight Ξ C E p ≤ fee (paidFive Ξ p) 30 + fee (additional Ξ p) 3 := by
  have y := mt (gapRequests a h hm c e).mpr g
  rw [weight,ite_eq_right n,Model.low,ite_eq_right (fun o => y o.1),zero_add,units]
  split
  next k =>
    rw [show fee (paidFive Ξ p) 30 = 30 from ite_eq_left ⟨n,k⟩]
    omega
  split
  next k =>
    rw [show fee (additional Ξ p) 3 = 3 from ite_eq_left ⟨n,k⟩]
    omega
  exact Nat.zero_le _

lemma simpleSplit (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (c : coherent Ξ) (d : Guard L C E)
    (z : Own C E p) (y : Gap L p) (n : ¬ Ext L (mark L p) 5) :
    weight Ξ C E p ≤ fee (used L C E p) 75 + fee (oddEnd L C E p) 75 := by
  have k : p ∉ near L := by
    intro u
    obtain ⟨D,_,_,_,g⟩ := nearExt a y.1.1 y.1.2 u
    exact n ⟨_,g,subset_union_left⟩
  have b := dominated a h hm c d p
  rw [cap,ite_eq_right k,ite_eq_left y.1,ite_eq_left ⟨z,n⟩] at b
  exact b.trans (min_le_right _ _)

theorem satisfies83 (a : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E)
    (c : coherent Ξ) (e : Ξ.card = (prim L).card) :
    Rules L C E (paidFive Ξ) (additional Ξ) (weight Ξ C E) := by
  have h := restrictOrd (weaken a) f.ll
  refine ⟨fun p => (dominated f.clean h hm c (bothGaps f) p).trans capBound,
    fun _ => offGap f.clean h hm c e,fun _ => simpleSplit f.clean h hm c (bothGaps f),
    fun _ => fiveIsLong f.clean h hm,?_,?_⟩
  · exact fun _ x _ u z => ⟨clearBlock a hm f c e (f.aa x) (.inl rfl)
      (f.al x Subset.rfl) u z,fourQuiet a hm f c e x u z⟩
  exact fun _ x _ u z => clearBlock a hm f c e (f.six.block _ x) (.inr rfl) (f.bl x Subset.rfl) u z

theorem gainVia83 (a : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E)
    (c : coherent Ξ) (e : Ξ.card = (prim L).card) :
    (∑ p ∈ allP L, weight Ξ C E p) + 450*(4*C.card+6*E.card) ≤
      ∑ p ∈ allP G, Return.update C E (weight Ξ C E) p :=
  lemma83II (Blocks.conditionOfOrdinary (weaken a) hm) hm f (satisfies83 a hm f c e)

end
end BES.Revision.Sparse
end
