module
public import Paper
@[expose] public section
/-!
Section 10. We assign 30 units on unfilled five-edge requests away
from the two-shadow, and 3 units on later unfilled requests.
Only one extra pair is requested per eligible root. This is in general
strictly sparser than the capacity function Ten.cap.
-/
namespace BES.Revision.Sparse
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open BES.Tree BES.Ten BES.Ten.Model
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α}
  {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}
  {U W₀ P₀ I₀ J₀ : Shape} {x y z : Node}
  {t v : Model m L} {Ξ : Finset (Model m L)}

/-- Select one of the cross pairs at a root if such pairs exist. -/
def extra (Ξ : Finset (Model m L)) (R : Fam α) : Fam α :=
  if h : (extraPairs Ξ R).Nonempty then {h.choose} else ∅

lemma extraSub : extra Ξ R ⊆ extraPairs Ξ R := by
  unfold extra
  split
  next h => exact singleton_subset_iff.mpr h.choose_spec
  exact empty_subset _

theorem extraCount :
    (extra Ξ R).card = if (extraPairs Ξ R).Nonempty then 1 else 0 := by
  unfold extra
  split <;> simp_all

def crossPair (Ξ : Finset (Model m L)) (p : Finset α) :=
  ∃ R ∈ ones L, p ∈ extra Ξ R

def request (Ξ : Finset (Model m L)) (p : Finset α) (j : ℕ) :=
  ∃ t ∈ Ξ, ∃ U, t.Req U j ∧ t.point U = p

/-- A level j request has 2j-1 witness edges. Extra requests have size 5. -/
def units (Ξ : Finset (Model m L)) (p : Finset α) : ℕ :=
  if request Ξ p 3 ∨ crossPair Ξ p then 30
  else if ∃ j, 4 ≤ j ∧ request Ξ p j then 3 else 0

/-- low accounts for the gaps. It includes the transfer of 75 along
a link at each end admitting a short witness. -/
def weight (Ξ : Finset (Model m L)) (C E : Finset (Fam α)) (p : Finset α) :=
  if p ∈ near L then 150 else low Ξ C E p + units Ξ p

lemma crossInfo (z : crossPair Ξ p) :
    ∃ t ∈ Ξ, ∃ B, t.Cross B ∧ p ∈ locks (t.mix B) := by
  obtain ⟨_,_,u⟩ := z
  obtain ⟨_,t,h,_,B,c,x⟩ := mem_filter.mp (extraSub u)
  exact ⟨t,h,B,c,x⟩

theorem crossDisjoint (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (z : crossPair Ξ p) {j : ℕ} (l : 3 ≤ j) (r : request Ξ p j) : False := by
  obtain ⟨_,_,_,c,x⟩ := crossInfo z
  obtain ⟨t,_,I,w,rfl⟩ := r
  exact c.off a h hm x t (highMem.mpr ⟨I,bill w (by omega) (by omega),rfl⟩)

theorem levels (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) (c : coherent Ξ)
    (x : request Ξ p i) (y : request Ξ p j) (li : 3 ≤ i) (lj : 3 ≤ j) : i = j := by
  obtain ⟨t,u,A,r,rfl⟩ := x
  obtain ⟨v,z,B,s,e⟩ := y
  have eq : t = v := by
    by_contra ne
    have w := disHigh a h hm c u z ne
    have l : t.point A ∈ t.high := highMem.mpr ⟨A,bill r (by omega) (by omega),rfl⟩
    have d : t.point A ∈ v.high := highMem.mpr ⟨B,bill s (by omega) (by omega),e⟩
    exact disjoint_left.mp w l d
  subst v
  have := s.unique r a h e
  subst B
  exact (qry.mp r.1).1.2.symm.trans (qry.mp s.1).1.2

theorem exactFee (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) (c : coherent Ξ)
    (l : 3 ≤ j) (r : request Ξ p j) : units Ξ p = charge j := by
  rw [units,charge,ite_eq_right (by omega : ¬ j ≤ 2)]
  by_cases e : j = 3
  · subst j
    rw [ite_eq_left (.inl r),ite_eq_left rfl]
  have u : ¬ (request Ξ p 3 ∨ crossPair Ξ p) :=
    fun z => z.elim (fun q => e (levels a h hm c r q l le_rfl)) (fun q => crossDisjoint a h hm q l r)
  rw [ite_eq_right u,ite_eq_right e,ite_eq_left ⟨j,by omega,r⟩]

theorem amountBound (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (c : coherent Ξ) (f : Guard L C E) (n : p ∉ near L) :
    low Ξ C E p + units Ξ p ≤ cap m L C E p := by
  have base := lowBound (Ξ:=Ξ) (C:=C) (E:=E) (p:=p) a h
  by_cases e : crossPair Ξ p
  · obtain ⟨_,_,_,y,u⟩ := crossInfo e
    rw [units,ite_eq_left (.inr e)]
    exact longRoom a h f (y.available a h hm u).1 n
  by_cases r : ∃ j, 3 ≤ j ∧ request Ξ p j
  · obtain ⟨j,l,z⟩ := r
    rw [exactFee a h hm c l z]
    obtain ⟨t,x,U,w,rfl⟩ := z
    have v := w.missingPay a h hm c x f l n
    rw [bank,ite_eq_right n] at v
    have k : 0 < factor m := lt_of_lt_of_le (by decide) (fac hm)
    have := Nat.le_of_mul_le_mul_right v k
    omega
  have nil : units Ξ p = 0 := by
    rw [units,ite_eq_right (not_or.mpr ⟨fun b => r ⟨3,le_rfl,b⟩,e⟩)]
    exact ite_eq_right fun ⟨j,l,o⟩ => r ⟨j,by omega,o⟩
  rw [nil,add_zero]
  exact base

theorem dominated (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (c : coherent Ξ) (f : Guard L C E) (p : Finset α) : weight Ξ C E p ≤ cap m L C E p := by
  by_cases n : p ∈ near L
  · rw [weight,ite_eq_left n,cap,ite_eq_left n]
  rw [weight,ite_eq_right n]
  exact amountBound a h hm c f n

/-- For accounting only. A filled request makes the allowance for
its two new edges available. All other requests use just their own units. -/
def credit (Ξ : Finset (Model m L)) (C E : Finset (Fam α)) (p : Finset α) :=
  if p ∈ near L then bank Ξ C E p else units Ξ p * factor m

def fund (Ξ : Finset (Model m L)) (C E : Finset (Fam α)) (t : Model m L) :=
  ∑ p ∈ t.high, credit Ξ C E p

def proceeds (Ξ : Finset (Model m L)) (C E : Finset (Fam α)) (t : Model m L) :=
  (∑ p ∈ t.small, low Ξ C E p)*factor m + fund Ξ C E t

lemma splitWeight (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) (p : Finset α) :
    fixed Ξ C E p + low Ξ C E p * factor m + credit Ξ C E p =
      weight Ξ C E p * factor m := by
  by_cases n : p ∈ near L
  · rw [credit,ite_eq_left n,priceEq a h hm,weight,ite_eq_left n,cap,ite_eq_left n]
  rw [credit,ite_eq_right n,fixed,ite_eq_right n,zero_add,weight,ite_eq_right n,add_mul]

lemma filled (w : t.Req U j) (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (l : 2 ≤ j) (y : t.ok (Tree.key U)) : credit Ξ C E (t.point U) = 300 := by
  obtain ⟨d,k⟩ := t.spec y
  have n : t.point U ∈ near L := nr.mpr (.inr ((diaBox a d).wit (mem_sdiff.mp k).1))
  rw [credit,ite_eq_left n,w.pay a h hm l y]

lemma laterCredit (w : t.Req U j) (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (c : coherent Ξ) (x : t ∈ Ξ) (l : 3 ≤ j) (n : t.point U ∉ near L) :
    charge j * factor m ≤ credit Ξ C E (t.point U) := by
  rw [credit,ite_eq_right n,exactFee a h hm c l ⟨t,x,U,w,rfl⟩]

lemma sumPoints (a : Clean L) (h : Ordinary m L) (t : Model m L)
    (s : Finset Shape) (u : ∀ I ∈ s, t.Billable I) :
    (∑ I ∈ s, credit Ξ C E (t.point I)) ≤ fund Ξ C E t := by
  have d : Set.InjOn t.point s := fun _ x _ y e => (u _ x).1.unique (u _ y).1 a h e
  have sub : s.image t.point ⊆ t.high := by
    intro p z
    obtain ⟨I,x,rfl⟩ := mem_image.mp z
    exact highMem.mpr ⟨_,u _ x,rfl⟩
  exact (sum_image d (f:=credit Ξ C E)).symm.le.trans (sum_le_sum_of_subset sub)

end
end BES.Revision.Sparse
end
