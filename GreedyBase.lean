module
public import ThinCount
@[expose] public section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}

/-- Candidate supports have r+2 points. Each candidate claims j pairs. -/
structure Board (ι : Type) (r k j : ℕ) where
  pt : ι → Finset ℕ
  pay : ι → System
  ar : ∀ i, (pt i).card = r+2
  charge : ∀ i, (pay i).card = j
  inside : ∀ i, pay i ⊆ (pt i).powersetCard 2
  jp : 1 ≤ j
  rp : 1 ≤ r

variable {H : Board ι r k j}

def Board.v (H : Board ι r k j) (S : Finset ι) := S.biUnion H.pt
def Board.paid (H : Board ι r k j) (S : Finset ι) := S.biUnion H.pay

lemma vMem (h : x ∈ S) : H.pt x ⊆ H.v S :=
  fun _ y => mem_biUnion.mpr ⟨x,h,y⟩
lemma paidMem (h : x ∈ S) : H.pay x ⊆ H.paid S :=
  fun _ y => mem_biUnion.mpr ⟨x,h,y⟩
lemma vMono (h : S ⊆ M) : H.v S ⊆ H.v M := biUnion_subset_biUnion_of_subset_left _ h
lemma paidMono (h : S ⊆ M) : H.paid S ⊆ H.paid M := biUnion_subset_biUnion_of_subset_left _ h

@[simp] lemma vIns : H.v (insert x S) = H.pt x ∪ H.v S := biUnion_insert
@[simp] lemma paidIns : H.paid (insert x S) = H.pay x ∪ H.paid S := biUnion_insert
lemma vUn : H.v (S ∪ M) = H.v S ∪ H.v M := union_biUnion
lemma paidUn : H.paid (S ∪ M) = H.paid S ∪ H.paid M := union_biUnion
@[simp] lemma vOne : H.v {x} = H.pt x := by simp [Board.v]
@[simp] lemma paidOne : H.paid {x} = H.pay x := by simp [Board.paid]
@[simp] lemma vEmpty : H.v ∅ = ∅ := by simp [Board.v]
@[simp] lemma paidEmpty : H.paid ∅ = ∅ := by simp [Board.paid]

lemma vUpper (H : Board ι r k j) (S : Finset ι) : (H.v S).card ≤ S.card*(r+2) := by
  have u : (H.v S).card ≤ ∑ x ∈ S, (H.pt x).card := card_biUnion_le
  simpa [H.ar,smul_eq_mul] using u

lemma paidUpper (H : Board ι r k j) (S : Finset ι) : (H.paid S).card ≤ S.card*j := by
  have u : (H.paid S).card ≤ ∑ x ∈ S, (H.pay x).card := card_biUnion_le
  simpa [H.charge,smul_eq_mul] using u

lemma pairInfo (m : p ∈ H.paid S) : p ⊆ H.v S ∧ p.card = 2 := by
  obtain ⟨x,h,y⟩ := mem_biUnion.mp m
  obtain ⟨u,c⟩ := mem_powersetCard.mp (H.inside _ y)
  exact ⟨u.trans (vMem h),c⟩

lemma pairDis (h : (H.pt x ∩ H.pt y).card ≤ 1) : Disjoint (H.pay x) (H.pay y) := by
  apply disjoint_left.mpr
  intro p m n
  obtain ⟨s,t⟩ := mem_powersetCard.mp (H.inside _ m)
  have u := card_le_card (subset_inter s (mem_powersetCard.mp (H.inside _ n)).1)
  omega

/-- A minimal overlap attaining the forbidden threshold. Strictly
    excessive overlaps will be deleted at the end. -/
structure Board.Crit (H : Board ι r k j) (C : Finset ι) : Prop where
  low : 3 ≤ C.card
  high : C.card ≤ k
  eq : (H.v C).card = r*C.card+2
  proper : ∀ S ⊂ C, 2 ≤ S.card → r*S.card+2 < (H.v S).card

def Board.Linear (H : Board ι r k j) (S : Finset ι) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (H.pt x ∩ H.pt y).card ≤ 2

def Board.Free (H : Board ι r k j) (M : Finset ι) (x : ι) :=
  Disjoint (H.pay x) (H.paid M) ∧ ∀ C, H.Crit C → x ∈ C → ¬ C.erase x ⊆ M

def Board.Indep (H : Board ι r k j) (M : Finset ι) := ∀ x ∈ M, H.Free (M.erase x) x
def Board.Ready (H : Board ι r k j) (X Y M : Finset ι) :=
  Y ⊆ M ∧ ∀ x ∈ X, H.Free M x

structure Board.Test (H : Board ι r k j) (X Y : Finset ι) : Prop where
  lin : H.Linear (X ∪ Y)
  ind : H.Indep Y
  free : ∀ x ∈ X, H.Free Y x

lemma Board.Free.out (h : H.Free M x) : x ∉ M := by
  intro m
  obtain ⟨p,t⟩ := card_pos.mp (show 0 < (H.pay x).card by rw [H.charge];exact H.jp)
  exact disjoint_left.mp h.1 t (paidMem m t)

lemma Board.Free.down (h : H.Free M x) (s : S ⊆ M) : H.Free S x :=
  ⟨Disjoint.mono_right (paidMono s) h.1,fun C c t u => h.2 C c t (u.trans s)⟩

lemma Board.Indep.down (h : H.Indep M) (s : S ⊆ M) : H.Indep S :=
  fun _ m => (h _ (s m)).down (erase_subset_erase _ s)

lemma Board.Indep.noCrit (h : H.Indep M) (c : H.Crit C) : ¬ C ⊆ M := by
  intro u
  have l := c.low
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < C.card by omega)
  exact (h _ (u m)).2 _ c m (erase_subset_erase x u)

lemma Board.Indep.add (h : H.Indep M) (g : H.Free M x) : H.Indep (insert x M) := by
  intro y hy
  rcases mem_insert.mp hy with rfl|m
  · rwa [erase_insert g.out]
  have ne : x ≠ y := fun e => g.out (e.symm ▸ m)
  rw [erase_insert_of_ne ne,Board.Free,paidIns]
  refine ⟨disjoint_union_right.mpr ⟨(Disjoint.mono_right (paidMem m) g.1).symm,(h _ m).1⟩,?_⟩
  intro C c t s
  by_cases u : x ∈ C
  · apply g.2 C c u
    intro i z
    obtain ⟨e,w⟩ := mem_erase.mp z
    by_cases j' : i = y
    · exact j' ▸ m
    exact mem_of_mem_erase ((mem_insert.mp (s (mem_erase.mpr ⟨j',w⟩))).resolve_left e)
  apply (h _ m).2 _ c t
  intro i z
  exact (mem_insert.mp (s z)).resolve_left (fun e => u (e ▸ mem_of_mem_erase z))

lemma Board.Test.dis (t : H.Test X Y) : Disjoint X Y :=
  disjoint_left.mpr fun _ m => (t.free _ m).out

lemma Board.Test.move (t : H.Test X Y) (m : y ∈ Y) : H.Test (insert y X) (Y.erase y) := by
  refine ⟨?_,t.ind.down (erase_subset _ _),?_⟩
  · rw [insert_union,← union_insert,insert_erase m]
    exact t.lin
  intro x h
  rcases mem_insert.mp h with rfl|a
  · exact t.ind _ m
  exact (t.free x a).down (erase_subset _ _)

end
end BES.Greedy
end
