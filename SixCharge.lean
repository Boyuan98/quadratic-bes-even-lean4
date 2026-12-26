module
public import SixBill
@[expose] public section
namespace BES.Six
open Finset Block Chains Reserve TypeA TypeB Incidence Growth GlobalCount Charge LinkCount
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}
variable {C I L : Finset (Fam α)} {M P U Z H E : Fam α}
theorem chargeSix (a : Adm k G) (hk : 12 ≤ k) (no : NoSix G) (sub : I ⊆ branches G) (closed : Shut G I) :
    ∃ Z C, Bill G I Z C ∧ 9*(∑ B ∈ I, B.card) ≤ 3*(I.biUnion near).card + I.card + Z.card + 2*C.card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|n
    · exact ⟨∅,∅,by simp [Bill],by simp⟩
    by_cases con : Linked I
    · have m := incidences a (by omega) I sub (I.biUnion near)
        (fun _ h => subset_biUnion_of_mem near h) n
      have bound : ∑ B ∈ I, 3*B.card ≤ ∑ B ∈ I, (near B).card := by
        apply sum_le_sum
        intro B h
        have b := branchMem.mp (sub h)
        exact (branchCount a b.conn b.sub (small a b (by omega)).1.le).2.2
      rw [← mul_sum] at bound
      by_cases big : 3 ≤ I.card
      · obtain ⟨C,p,z⟩ := spanning a sub closed con big
        obtain ⟨Z,D,h,w⟩ := billBig a hk no p
        exact ⟨Z,D,h,by omega⟩
      by_cases two : 2 ≤ I.card
      · obtain ⟨Z,D,h,w⟩ := billSmall a hk no sub closed con two
        exact ⟨Z,D,h,by omega⟩
      exact ⟨∅,∅,by simp [Bill],by omega⟩
    unfold Linked at con
    push Not at con
    obtain ⟨L,s,l,ne,sep⟩ := con
    have diff : I \ (I \ L) = L := by ext; simp; grind
    have smallL : L ⊂ I := ⟨s,fun h => ne (Subset.antisymm s h)⟩
    have smallR : I \ L ⊂ I := by
      obtain ⟨B,b⟩ := l
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (s b))).2 b⟩
    obtain ⟨Z,C,y,c⟩ := ih L smallL (s.trans sub) (shutPart a sub closed s sep)
    obtain ⟨W,E,z,e⟩ := ih _ smallR (sdiff_subset.trans sub)
      (shutPart a sub closed sdiff_subset (by rw [diff];exact sep.symm))
    have out : ∀ K : Fam α, K.Nonempty → K ⊆ L.biUnion id → K ⊆ (I \ L).biUnion id → False := by
      rintro K ⟨f,m⟩ u v
      obtain ⟨B,b,h⟩ := mem_biUnion.mp (v m)
      obtain ⟨r,o⟩ := mem_sdiff.mp b
      exact disjoint_left.mp (disjointEdges a (s.trans sub) (branchMem.mp (sub r)) o) h (u m)
    have d : Disjoint C E := by
      apply disjoint_left.mpr
      intro K i j
      obtain ⟨u,F,A,M,t⟩ := y.2 K i
      have := ksize a t.ker
      exact out K (card_pos.mp (by omega)) u (z.2 K j).1
    have dz : Disjoint Z W := by
      apply disjoint_left.mpr
      intro p i j
      rcases (y.1 p i).2 with ⟨K,u,h⟩|⟨m,g⟩ <;>
        rcases (z.1 p j).2 with ⟨J,v,w⟩|⟨r,t⟩
      · exact out K h.tight.1 u ((unique3 a hk no h w).symm ▸ v)
      · exact t.2 ⟨K,h⟩
      · exact g.2 ⟨J,w⟩
      · exact disjoint_left.mp sep m r
    have yl := y.mono s
    have zr := z.mono (show I \ L ⊆ I from sdiff_subset)
    refine ⟨Z ∪ W,C ∪ E,⟨?_,?_⟩,?_⟩
    · exact fun p i => (mem_union.mp i).elim (yl.1 p) (zr.1 p)
    · exact fun K i => (mem_union.mp i).elim (yl.2 K) (zr.2 K)
    have eq : I.biUnion near = L.biUnion near ∪ (I \ L).biUnion near := by
      rw [← union_biUnion,union_sdiff_of_subset s]
    have total := sum_sdiff s (f := fun B => B.card)
    have count := card_sdiff_add_card_eq_card s
    rw [eq,card_union_of_disjoint sep,card_union_of_disjoint d,card_union_of_disjoint dz]
    omega


lemma countTiles (a : Adm k G) (hk : 12 ≤ k) (six : 6 ∣ k)
    (h : ∀ K ∈ C, Rich G K) :
    ∃ M : Fam α, 2*C.card ≤ M.card ∧ ∀ p ∈ M, Nested G p := by
  unfold Rich at h
  choose! f g m t using h
  let P := C.biUnion m
  refine ⟨P,?_,?_⟩
  · rcases C.eq_empty_or_nonempty with rfl|n
    · simp
    let r := fun K p => p ∈ m K
    have u := peel r C P (fun A s Q _ => forest a hk six (f:=f) (g:=g) (m:=m)
      (fun K w => t K (s w)) (P:=Q)) (by have := card_pos.mpr n;omega)
    have e : ∀ K ∈ C, deg r P K = 3 := by
      intro K i
      have sub : m K ⊆ P := subset_biUnion_of_mem m i
      have eq : @Finset.filter _ (r K) (fun x => Classical.propDecidable (r K x)) P = m K := by
        ext p
        rw [@Finset.mem_filter _ (r K) (fun x => Classical.propDecidable (r K x))]
        exact ⟨And.right,fun z => ⟨sub z,z⟩⟩
      unfold deg
      rw [eq,(t K i).mc]
    rw [sum_congr rfl e,sum_const,smul_eq_mul] at u
    omega
  intro p i
  obtain ⟨K,v,w⟩ := mem_biUnion.mp i
  have y := t K v
  obtain ⟨c,l,o,_⟩ := y.marks p w
  exact ⟨o,_,_,y.sub,y.top,y.ft,y.atight,y.fc,y.ac,c,l⟩
end BES.Six
end
