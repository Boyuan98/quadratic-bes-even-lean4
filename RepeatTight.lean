module
public import RepeatParts
@[expose] public section
namespace BES.Construct
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {I J : Finset α} {X : α → Finset ℕ} {B : α → Fam ℕ} {i : α}
open Seeds
variable {E L A : α → System} {k d β : ℕ} {S : System}

/-- Separate the consequences of sparsity from those of repeated unpaid pairs.
    Equality requires *every* local subsystem to be tight and to keep every
    contact point with all other participating copies. -/
lemma Pile.localize (b : Pile k d β I E L) (hk : 2 ≤ k)
    (s : S ⊆ I.biUnion E) (n : S.Nonempty) (l : S.card ≤ k) :
    S.card + 2 ≤ (V S).card ∧ (Tight S →
      ∃ J ⊆ I, ∃ A : α → System, J.Nonempty ∧ J.card ≤ S.card ∧
        S = J.biUnion A ∧ S.card = vol A J ∧
        (∀ i ∈ J, A i ⊆ E i ∧ Tight (A i) ∧ (A i).card ≤ k) ∧
        vol (verts E) J + 2 = 2*J.card + (J.biUnion (verts E)).card ∧
        (∀ i ∈ J, verts E i ∩ (J.erase i).biUnion (verts E) ⊆ verts A i)) := by
  obtain ⟨J,u,A,ne,sz,a,eq,c,v⟩ := b.splitParts hk s n
  have small : ∀ i ∈ J, (A i).card ≤ k := by
    intro i h
    have r : A i ⊆ S := by
      rw [eq]
      exact fun _ m => mem_biUnion.mpr ⟨_,h,m⟩
    exact (card_le_card r).trans l
  have cost : ∀ i ∈ J, (A i).card + 2 ≤ (verts A i).card :=
    fun i h => (b.seed i (u h)).sparse _ (a i h).1 (a i h).2 (small i h)
  have y := sum_le_sum cost
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm J.card] at y
  change vol A J + 2*J.card ≤ vol (verts A) J at y
  have fit : ∀ i ∈ J, verts A i ⊆ verts E i := fun i h => monoV (a i h).1
  have r := shrink fit
  have thin : Thin (verts E) J :=
    fun K t z => b.thin _ (t.trans u) z ((card_le_card t).trans (sz.trans l))
  have t := thin J Subset.rfl ne
  refine ⟨by rw [v];omega,fun tight => ?_⟩
  have te := tight.2
  rw [v] at te
  have every : ∀ i ∈ J, Tight (A i) := by
    intro i h
    refine ⟨(a i h).2,?_⟩
    have x := sum_le_sum (s:=J.erase i) (fun j z => cost j (mem_of_mem_erase z))
    rw [sum_add_distrib,sum_const,smul_eq_mul] at x
    have e := sum_erase_add _ (fun j => (A j).card) h
    have f := sum_erase_add _ (fun j => (verts A j).card) h
    have q := card_erase_add_one h
    have z := cost i h
    change (verts A i).card = (A i).card+2
    unfold vol at *
    omega
  exact ⟨J,u,A,ne,sz,eq,c,fun i h => ⟨(a i h).1,every i h,small i h⟩,by omega,
    fun _ h => retains fit (by omega) h⟩

lemma Batch.inside (b : Batch k d β I E L) (hk : 2 ≤ k) (hb : 2 ≤ β ∨ d = 1)
    (s : S ⊆ I.biUnion E) (tight : Tight S) (l : S.card ≤ k) :
    (3 ≤ S.card → d ∣ S.card) ∧
    (S.card ≤ 2*β+1 → ∃ i ∈ I, S ⊆ E i) := by
  obtain ⟨J,u,A,ne,sz,eq,c,a,t,keep⟩ := (b.pile.localize hk s tight.1 l).2 tight
  by_cases w : J.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp w
    rw [singleton_biUnion] at eq
    subst S
    have h := mem_singleton_self i
    exact ⟨(b.seed i (u h)).divides _ (a i h).1 tight l,fun _ => ⟨i,u h,(a i h).1⟩⟩
  have thin : Thin (verts E) J :=
    fun K v z => b.thin _ (v.trans u) z ((card_le_card v).trans (sz.trans l))
  have two : 2 ≤ J.card := by have := card_pos.mpr ne; omega
  have many := b.count _ u two (sz.trans l) t
  have f : Fits (verts E) (unpaid E L) J := fun _ _ => sdiff_subset
  have big : ∀ i ∈ J, β + 1 ≤ (A i).card := by
    intro i h
    obtain ⟨p,m,z⟩ := noIsolated f thin two many h
    obtain ⟨j,g,o⟩ := mem_biUnion.mp z
    have q := mem_of_mem_erase g
    obtain ⟨sub,pc⟩ := mem_powersetCard.mp (f i h m)
    have sub' := (mem_powersetCard.mp (f j q o)).1
    have meet : p ⊆ verts E i ∩ (J.erase i).biUnion (verts E) :=
      subset_inter sub (fun _ e => mem_biUnion.mpr ⟨j,g,sub' e⟩)
    have z' := keep i h
    by_contra! bad
    exact (mem_sdiff.mp m).2 ((b.seed i (u h)).paid _ (a i h).1 (a i h).2.1
      (a i h).2.2 (by omega) (mem_powersetCard.mpr ⟨meet.trans z',pc⟩))
  constructor
  · intro _
    by_cases dz : d = 1
    · rw [dz];exact one_dvd _
    have bb := hb.resolve_right dz
    rw [c]
    apply Finset.dvd_sum
    intro i h
    exact (b.seed i (u h)).divides _ (a i h).1 (a i h).2.1 (a i h).2.2 (by have := big i h;omega)
  intro low
  have x := sum_le_sum big
  rw [sum_const,smul_eq_mul] at x
  have q := Nat.mul_le_mul_right (β+1) two
  unfold vol at c
  omega

lemma Batch.analyzeWith (b : Batch k d β I E L) (hk : 2 ≤ k) (hb : 2 ≤ β ∨ d = 1)
    (s : S ⊆ I.biUnion E) (n : S.Nonempty) (l : S.card ≤ k) :
    S.card + 2 ≤ (V S).card ∧ (Tight S →
      (3 ≤ S.card → d ∣ S.card) ∧
      (S.card ≤ 2*β+1 → (V S).powersetCard 2 ⊆ I.biUnion (shadowAll E))) := by
  refine ⟨(b.pile.localize hk s n l).1,fun tight => ?_⟩
  obtain ⟨u,v⟩ := b.inside hk hb s tight l
  refine ⟨u,fun q p m => ?_⟩
  obtain ⟨i,h,z⟩ := v q
  obtain ⟨sub,pc⟩ := mem_powersetCard.mp m
  exact mem_biUnion.mpr ⟨i,h,mem_powersetCard.mpr ⟨sub.trans (monoV z),pc⟩⟩

lemma Batch.analyze (b : Batch k d β I E L) (hk : 2 ≤ k) (hb : 2 ≤ β)
    (s : S ⊆ I.biUnion E) (n : S.Nonempty) (l : S.card ≤ k) :
    S.card + 2 ≤ (V S).card ∧ (Tight S →
      (3 ≤ S.card → d ∣ S.card) ∧
      (S.card ≤ 2*β+1 → (V S).powersetCard 2 ⊆ I.biUnion (shadowAll E))) :=
  b.analyzeWith hk (.inl hb) s n l

end
end BES.Construct
end
