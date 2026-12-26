module
public import RepeatCore
public import Seeds
@[expose] public section
namespace BES.Construct
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {I J : Finset α} {X : α → Finset ℕ} {B : α → Fam ℕ} {i : α}
open Seeds
variable {E L A : α → System} {k d β : ℕ} {S : System}

def verts (E : α → System) (i : α) := V (E i)
def unpaid (E L : α → System) (i : α) := (verts E i).powersetCard 2 \ L i
def shadowAll (E : α → System) (i : α) := (verts E i).powersetCard 2

structure Pile (k d β : ℕ) (I : Finset α) (E L : α → System) : Prop where
  seed : ∀ i ∈ I, Valid k d β (E i) (L i)
  thin : ∀ J ⊆ I, J.Nonempty → J.card ≤ k →
    vol (verts E) J + 2 ≤ 2*J.card + (J.biUnion (verts E)).card

structure Batch (k d β : ℕ) (I : Finset α) (E L : α → System) : Prop where
  seed : ∀ i ∈ I, Valid k d β (E i) (L i)
  thin : ∀ J ⊆ I, J.Nonempty → J.card ≤ k →
    vol (verts E) J + 2 ≤ 2*J.card + (J.biUnion (verts E)).card
  count : ∀ J ⊆ I, 2 ≤ J.card → J.card ≤ k →
    vol (verts E) J + 2 = 2*J.card + (J.biUnion (verts E)).card →
    J.card + (J.biUnion (unpaid E L)).card ≤ vol (unpaid E L) J + 1


omit [DecidableEq α] in
lemma Batch.pile (b : Batch k d β I E L) : Pile k d β I E L := ⟨b.seed,b.thin⟩

lemma Pile.sep (b : Pile k d β I E L) (hk : 2 ≤ k) :
    (I : Set α).PairwiseDisjoint E := by
  intro i hi j hj ne
  have s : ({i,j} : Finset α) ⊆ I := insert_subset hi (singleton_subset_iff.mpr hj)
  have x := b.thin _ s (insert_nonempty _ _) (by rw [card_pair ne];exact hk)
  rw [vol,sum_pair ne,card_pair ne,biUnion_insert,singleton_biUnion] at x
  apply disjoint_left.mpr
  intro e u v
  have a : e ⊆ verts E i ∩ verts E j := subset_inter (Block.edgeV u) (Block.edgeV v)
  have c := card_le_card a
  have t := (b.seed _ hi).triple _ u
  have y := card_union_add_card_inter (verts E i) (verts E j)
  omega

lemma Pile.splitParts (b : Pile k d β I E L) (hk : 2 ≤ k)
    (s : S ⊆ I.biUnion E) (n : S.Nonempty) :
    ∃ J ⊆ I, ∃ A : α → System, J.Nonempty ∧ J.card ≤ S.card ∧
      (∀ i ∈ J, A i ⊆ E i ∧ (A i).Nonempty) ∧
      S = J.biUnion A ∧ S.card = vol A J ∧ V S = J.biUnion (verts A) := by
  let A := fun i => S ∩ E i
  let J := I.filter (fun i => (A i).Nonempty)
  have u : J ⊆ I := filter_subset _ _
  have a : ∀ i ∈ J, A i ⊆ E i ∧ (A i).Nonempty :=
    fun _ h => ⟨inter_subset_right,(mem_filter.mp h).2⟩
  have eq : S = J.biUnion A := by
    ext e
    constructor
    · intro he
      obtain ⟨i,t,r⟩ := mem_biUnion.mp (s he)
      have y : e ∈ A i := mem_inter.mpr ⟨he,r⟩
      exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨t,⟨e,y⟩⟩,y⟩
    intro he
    obtain ⟨i,_,r⟩ := mem_biUnion.mp he
    exact (mem_inter.mp r).1
  have pw : (J : Set α).PairwiseDisjoint A :=
    fun i hi j hj ne => Disjoint.mono (a _ hi).1 (a _ hj).1 (b.sep hk (u hi) (u hj) ne)
  have c : S.card = vol A J := (congrArg card eq).trans (card_biUnion pw)
  have l : ∑ _i ∈ J, 1 ≤ vol A J :=
    sum_le_sum (fun i h => card_pos.mpr (a i h).2)
  simp at l
  refine ⟨J,u,A,?_,by omega,a,eq,c,?_⟩
  · by_contra! h
    simp [h] at eq
    exact n.ne_empty eq
  rw [eq]
  ext x
  simp only [verts,V,mem_biUnion,id_eq]
  constructor
  · rintro ⟨e,⟨i,h,y⟩,m⟩
    exact ⟨i,h,e,y,m⟩
  rintro ⟨i,h,e,y,m⟩
  exact ⟨e,⟨i,h,y⟩,m⟩

lemma Batch.sep (b : Batch k d β I E L) (hk : 2 ≤ k) :
    (I : Set α).PairwiseDisjoint E := b.pile.sep hk

lemma splitParts (b : Batch k d β I E L) (hk : 2 ≤ k)
    (s : S ⊆ I.biUnion E) (n : S.Nonempty) :
    ∃ J ⊆ I, ∃ A : α → System, J.Nonempty ∧ J.card ≤ S.card ∧
      (∀ i ∈ J, A i ⊆ E i ∧ (A i).Nonempty) ∧
      S = J.biUnion A ∧ S.card = vol A J ∧ V S = J.biUnion (verts A) := b.pile.splitParts hk s n

end
end BES.Construct
end
