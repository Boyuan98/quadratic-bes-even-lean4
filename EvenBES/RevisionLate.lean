module
public import RevisionReturnII
public import RevisionPaths
@[expose] public section
/-!
Section 11 supplies the local hypotheses of 8.3 for exactly the paid
requests. In particular, additional pairs are not taken from a larger
envelope. Membership in Gap is equivalent to a size-three request,
including a filled gap or a transfer with zero weight.
-/
namespace BES.Revision.Sparse
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open BES.Tree BES.Ten BES.Ten.Model
open BES.Revision.Return
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y H M P L : Fam α}
  {p q r : Finset α} {i j n m b : ℕ} {C E : Finset (Fam α)} {Ξ : Finset (Model m L)}

def paidFive (Ξ : Finset (Model m L)) (p : Finset α) :=
  p ∉ near L ∧ (request Ξ p 3 ∨ crossPair Ξ p)
def additional (Ξ : Finset (Model m L)) (p : Finset α) :=
  p ∉ near L ∧ ∃ j, 4 ≤ j ∧ request Ξ p j

theorem gapRequests (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (c : coherent Ξ) (e : Ξ.card = (prim L).card) : Gap L p ↔ early Ξ p := by
  rw [gapIff a]
  constructor
  · rintro ⟨R,D,u,y⟩
    have z : D ∈ prim L := mem_filter.mpr ⟨branchMem.mpr u.2.1.1,R,u⟩
    rw [← completePrimaries c e] at z
    obtain ⟨t,x,rfl⟩ := mem_image.mp z
    have ne := sameRoot a (.inl u) (.inl t.first)
    subst R
    have eq : (query t.ok 2).image t.point = t.small := by
      refine eq_of_subset_of_card_le (fun _ g => ?_) ?_
      · obtain ⟨I,o,rfl⟩ := mem_image.mp g
        exact (twoReq hm o).gap a h
      rw [card_image_of_injOn,t.secondQ,Model.small,(firstBox a t.first).2]
      exact fun _ i _ j d => (twoReq hm i).unique (twoReq hm j) a h d
    change p ∈ t.small at y
    rw [← eq] at y
    obtain ⟨I,g,rfl⟩ := mem_image.mp y
    exact ⟨t,x,I,twoReq hm g,rfl⟩
  rintro ⟨t,_,U,w,rfl⟩
  exact ⟨_,_,t.first,w.gap a h⟩

lemma fiveIsLong (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (y : paidFive Ξ p) : Long L p := by
  rcases y.2 with ⟨t,_,U,w,rfl⟩|z
  · exact w.long a h
  obtain ⟨_,_,_,b,k⟩ := crossInfo z
  exact (b.available a h hm k).1

lemma lateNotFive (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (c : coherent Ξ) (z : additional Ξ p) : ¬ paidFive Ξ p := by
  obtain ⟨j,g,u⟩ := z.2
  rintro ⟨_,s|s⟩
  · have := levels a h hm c u s (by omega) le_rfl
    omega
  exact crossDisjoint a h hm s (by omega) u

lemma lateNotGap (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (c : coherent Ξ) (e : Ξ.card = (prim L).card)
    (z : additional Ξ p) : ¬ Gap L p := by
  intro y
  obtain ⟨_,j,l,t,x,U,w,rfl⟩ := z
  obtain ⟨v,o,J,s,g⟩ := (gapRequests a h hm c e).mp y
  by_cases r : t.D = v.D
  · have eq := c x o r
    subst v
    have d := s.unique w a h g
    have := (qry.mp s.1).1.2
    have := (qry.mp w.1).1.2
    subst J
    omega
  exact w.different s a h hm (by omega) r (by omega) g.symm

lemma latePath (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (z : additional Ξ p) : ∃ i, 7 ≤ i ∧ Tall m L p i := by
  obtain ⟨_,j,l,_,_,_,w,rfl⟩ := z
  exact ⟨2*j-1,by omega,w.tall a h hm l⟩

theorem fixedOffset (h : Residual 12 m G) (hm : 2 ≤ m) (t : Tall m L p i)
    (lo : 7 ≤ i) (s : L ⊆ G) (a : Span G A j) (v : p ∈ allP A)
    (o : j % 2 = 1) (l : j ≤ 11)
    (dis : ∀ T n, Box L T n → p ∈ allP T → n+j ≤ 12*m → Disjoint A T) : False := by
  obtain ⟨f,g,w⟩ := t.path
  have oi := t.odd
  have hi := t.high
  have path : ∀ n, i ≤ n → n ≤ reach m i → n%2=1 → n+j ≤ 12*m →
      Span G (f n) n ∧ p ∈ allP (f n) ∧ Disjoint A (f n) := by
    intro n a b c d
    obtain ⟨z,y⟩ := w n a b c
    exact ⟨spanBox (liftBox z s),y,dis _ _ z y d⟩
  by_cases y : i=7
  · subst i
    obtain ⟨_,r,t',u,q,k⟩ := Paths.sevenLengths o l
    have h18 := path (18-j) r (u.trans k) t' (by omega)
    have h24 := path (24-j) (r.trans u) k q (by omega)
    have c := a.join h18.1 h18.2.2 v h18.2.1
    have d := a.join h24.1 h24.2.2 v h24.2.1
    rw [Nat.add_sub_of_le (by omega : j ≤ 18)] at c
    rw [Nat.add_sub_of_le (by omega : j ≤ 24)] at d
    exact no1824 h hm c d (union_subset_union Subset.rfl (g u))
  exact Paths.noOverlap (weaken h) hm (by omega) (by omega) oi o (.inr l) a v f g path

theorem atBlock (h : Residual 12 m G) (hm : 2 ≤ m) (t : Tall m L p i) (lo : 7 ≤ i)
    (s : L ⊆ G) (a : Box G A b) (d : Disjoint A L) (v : p ∈ allP A)
    (e : b = 4 ∨ b = 6) (y : Box G T j) (u : Disjoint A T) (o : j % 2 = 1)
    (l : j ≤ 5) (z : q ∈ allP A) (x : q ∈ allP T) (ne : p ≠ q ∨ Disjoint T L) : False := by
  apply fixedOffset h hm t lo s ((spanBox a).join (spanBox y) u z x)
    (allMono subset_union_left v) (by omega) (by omega)
  intro W n g r bound
  have dw := Disjoint.mono_right g.sub d
  refine disjoint_union_left.mpr ⟨dw,?_⟩
  rcases ne with nn|dd
  · exact separate h.adm a.sub y.sub (g.sub.trans s) a.t y.t g.t u dw
      (by rw [a.c,y.c,g.c];omega) (mem_powersetCard.mp z).2 (mem_powersetCard.mp v).2
      nn.symm (mem_powersetCard.mp x).1 (mem_powersetCard.mp z).1
      (mem_powersetCard.mp r).1 (mem_powersetCard.mp v).1
  exact Disjoint.mono_right g.sub dd

end
end BES.Revision.Sparse
end
