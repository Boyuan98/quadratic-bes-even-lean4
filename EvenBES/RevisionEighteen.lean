module
public import RevisionSubsums
@[expose] public section
/-!
The separate 18-edge case of Section 6.2. Seven is never used
as a witness size here. The four sizes 1,...,4 are a subset of the
proper divisors of 12. Each six-edge set has at most one neighbour.
Each repeated pair costs one half per incident set.
-/
namespace BES.Revision.Eighteen
open Finset Block Incidence Six GlobalCount LinkCount External Nine Seven Eight Ten
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {H G B D Y : Fam α} {p q : Finset α}
  {C : Finset (Fam α)}

lemma outside (a : Adm 18 H) (f : Strip H G C 6) (x : B ∈ C) : Outside 18 12 H B G := by
  have b := f.block _ x
  refine ⟨a,b.sub,f.sub,b.t,f.sep _ x,by rw [b.c],?_⟩
  intro S s c
  have z : (S ∪ B).card = 18 := by
    rw [card_union_of_disjoint (Disjoint.mono_left s (f.sep _ x).symm),b.c,c]
  have k := (a.2 _ (union_subset (s.trans f.sub) b.sub)
    (b.t.1.mono subset_union_right) z.le).2 z
  have eq := counts S B
  have e := card_sdiff_add_card_inter (V S) (V B)
  rw [b.t.2,b.c] at eq
  rw [z] at k
  omega

lemma countInter (I J : Fam α) : cnt I (· ∈ J) = (I ∩ J).card := by
  unfold cnt
  congr 1
  ext p
  simp

lemma elevenHits (a : Adm 18 H) (f : Strip H G C 6) (x : B ∈ C) :
    cnt (allP B) (· ∈ pairs G 4) ≤ 11 := by
  rw [countInter]
  apply Subsums.localBound (outside a f x)
  intro p u
  obtain ⟨i,j⟩ := mem_inter.mp u
  refine ⟨(mem_powersetCard.mp i).1,?_⟩
  obtain ⟨n,l,t⟩ := memPairs.mp j
  have pos : 0 < n := by
    obtain ⟨_,S,_,g,k,_⟩ := t
    exact k ▸ card_pos.mpr g.1
  interval_cases n <;> tauto

lemma matching (a : Adm 18 H) (f : Strip H G C 6)
    (x : B ∈ C) (y : D ∈ C) (z : Y ∈ C) (d : B ≠ D) (e : B ≠ Y)
    (u : p ∈ allP B) (w : p ∈ allP D) (s : q ∈ allP B) (k : q ∈ allP Y) :
    D = Y ∧ p = q := by
  have b := f.block _ x
  have t := f.block _ y
  have eq : D = Y := by
    by_contra n
    have m := (spanBox b).join (spanBox t) (f.pw x y d) u w
    have j := m.join (spanBox (f.block _ z)) (disjoint_union_left.mpr
      ⟨f.pw x z e,f.pw y z n⟩) (allMono subset_union_left s) k
    exact (Nat.lt_irrefl 18) (j.force a le_rfl).2
  subst Y
  obtain ⟨pb,pc⟩ := mem_powersetCard.mp u
  obtain ⟨qb,qc⟩ := mem_powersetCard.mp s
  have i := subset_inter pb (mem_powersetCard.mp w).1
  have j := subset_inter qb (mem_powersetCard.mp k).1
  have := card_le_card i
  have l := (glue a b.sub t.sub b.t t.t (f.pw x y d)
    (by rw [b.c,t.c];decide) (by omega)).2.2
  exact ⟨rfl,(eq_of_subset_of_card_le i (by omega)).trans
    (eq_of_subset_of_card_le j (by omega)).symm⟩

def deduction (G : Fam α) (C : Finset (Fam α)) (B : Fam α) (p : Finset α) :=
  fee (p ∈ pairs G 4) 2 + fee (mate C B p) 1

lemma budget (a : Adm 18 H) (f : Strip H G C 6) (x : B ∈ C) :
    ∑ p ∈ allP B, deduction G C B p ≤ 23 := by
  have t : cnt (allP B) (mate C B) ≤ 1 := by
    apply cntOne
    rintro _ u ⟨_,v,j,w⟩ _ i ⟨_,k,l,h⟩ n
    exact n (matching a f x v k j l u w i h).2
  have := elevenHits a f x
  unfold deduction
  rw [sum_add_distrib,sumFee,sumFee]
  change 2*cnt (allP B) (· ∈ pairs G 4) + _ ≤ _
  omega

lemma pointwise (a : Adm 18 H) (f : Strip H G C 6) (p : Finset α) :
    fee (p ∈ pairs G 4) 2 + 2*(owners C p).card ≤
    fee (p ∈ pairs H 6) 2 + ∑ B ∈ owners C p, deduction G C B p := by
  by_cases has : inside C p
  · obtain ⟨B,x,u⟩ := has
    have h : p ∈ pairs H 6 := memPairs.mpr ⟨6,le_rfl,(f.block _ x).wit u⟩
    rw [show fee (p ∈ pairs H 6) 2 = 2 from ite_eq_left h]
    by_cases g : mate C B p
    · obtain ⟨D,y,n,v⟩ := g
      have eq : owners C p = {B,D} := by
        ext X
        rw [owns,mem_insert,mem_singleton]
        refine ⟨fun ⟨z,w⟩ => ?_,?_⟩
        · by_cases m : B = X
          · exact .inl m.symm
          exact .inr (matching a f x y z n m u v u w).1.symm
        rintro (rfl|rfl) <;> exact ⟨by assumption,by assumption⟩
      rw [eq,card_pair n,sum_pair n]
      unfold deduction fee
      rw [ite_eq_left (show mate C B p from ⟨D,y,n,v⟩),ite_eq_left (show mate C D p from ⟨B,x,n.symm,u⟩)]
      omega
    have eq : owners C p = {B} := by
      ext D
      rw [owns,mem_singleton]
      refine ⟨fun ⟨y,v⟩ => ?_,by rintro rfl;exact ⟨x,u⟩⟩
      by_contra n
      exact g ⟨D,y,Ne.symm n,v⟩
    rw [eq,card_singleton,sum_singleton,deduction]
    omega
  rw [Eight.none has,card_empty,sum_empty]
  by_cases g : p ∈ pairs G 4
  · have u : p ∈ pairs H 6 := monoPairs f.sub (by decide) g
    simp [fee,g,u]
  simp [fee,g]

lemma sumPairs (s : G ⊆ H) (n : ℕ) :
    ∑ p ∈ allP H, fee (p ∈ pairs G n) 2 = 2*(pairs G n).card := by
  have u : pairs G n ⊆ allP H := (filter_subset _ _).trans (allMono s)
  rw [sumFee]
  change 2*cnt (allP H) (· ∈ pairs G n) = _
  rw [countInter,inter_eq_right.mpr u]

theorem restore18 (a : Adm 18 H) : 11*H.card ≤ 4*(pairs H 6).card := by
  obtain ⟨G,C,f⟩ := strip H 6
  have sub : ∀ B ∈ C, B ⊆ H := fun _ x => (f.block _ x).sub
  have inc := sum_le_sum (s:=allP H) (fun p _ => pointwise a f p)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sumPairs f.sub,sumPairs Subset.rfl,
    transposeCard sub (i:=28) (fun _ x => (f.block _ x).count),transposeCost sub] at inc
  have loss := sum_le_sum (s:=C) fun _ x => budget a f x
  rw [sum_const,smul_eq_mul] at loss
  have h := theorem61 (restricted a f.sub) (by decide) (by decide) f.stop
  have j : pairs G 2 ⊆ pairs G 4 := monoPairs Subset.rfl (by decide)
  have r : pairs G 3 ⊆ pairs G 4 := monoPairs Subset.rfl (by decide)
  have l := card_le_card (sdiff_subset_sdiff r (Subset.rfl : pairs G 2 ⊆ pairs G 2))
  have k := card_sdiff_add_card_eq_card j
  have t := f.count
  omega

end
end BES.Revision.Eighteen
end
