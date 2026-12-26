module
public import TemplateNoSix
@[expose] public section
/-! Keep both marks on every link, even in a component of two branches.
    The disjointness argument uses the no-six-set condition. -/
namespace BES.Templates
open Finset Block Chains Reserve TypeA TypeB Incidence Growth GlobalCount Charge LinkCount External Six
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {p q : Finset α}
  {C I L : Finset (Fam α)} {M Z : Fam α}

def LinkedSet (G : Fam α) (I C : Finset (Fam α)) : Prop :=
  ∀ K ∈ C, Kernel G K ∧ K ⊆ I.biUnion id

lemma chooseLinks (a : Adm k G) (sub : I ⊆ branches G) (closed : Shut G I)
    (con : Linked I) : ∃ C, LinkedSet G I C ∧ I.card ≤ C.card + 1 := by
  by_cases big : 3 ≤ I.card
  · obtain ⟨C,y,z⟩ := spanning a sub closed con big
    exact ⟨C,fun K v => ⟨activeKernel (y K v).1,(y K v).2⟩,z⟩
  by_cases b : 2 ≤ I.card
  case neg => exact ⟨∅,by simp [LinkedSet],by simp;omega⟩
  obtain ⟨B,i⟩ := card_pos.mp (show 0 < I.card by omega)
  have s := singleton_subset_iff.mpr i
  have ne : ({B} : Finset (Fam α)) ≠ I := fun e => by rw [← e,card_singleton] at b;omega
  obtain ⟨U,h,D,d,out,p,cb,cd,x,y⟩ := cut sub con s (by simp) ne
  have choice : ∃ H ∈ I, ∃ J ∈ I, H ≠ J ∧ p ∈ near H ∧ p ∈ near J ∧
      (p ∈ shadow G → p ∈ shadow H) := by
    by_cases t : p ∈ shadow G
    · obtain ⟨H,r,v⟩ := closed p (mem_biUnion.mpr ⟨U,s h,x⟩) t
      have z := shNear (tripleSub a (branchMem.mp (sub r)).sub) v
      by_cases u : H = U
      · subst H; exact ⟨U,s h,D,d,fun eq => out (eq ▸ h),z,y,fun _ => v⟩
      exact ⟨H,r,U,s h,u,z,x,fun _ => v⟩
    exact ⟨U,s h,D,d,fun eq => out (eq ▸ h),x,y,fun m => (t m).elim⟩
  obtain ⟨H,m,J,j,diff,u,v,o⟩ := choice
  obtain ⟨X,Y,l⟩ := Charge.link a (branchMem.mp (sub m)) (branchMem.mp (sub j)) diff u v o
  have inc : X ∪ Y ⊆ I.biUnion id := union_subset (l.x.trans (subset_biUnion_of_mem id m))
    (l.y.trans (subset_biUnion_of_mem id j))
  refine ⟨{X ∪ Y},?_,by rw [card_singleton];omega⟩
  intro K v
  rw [mem_singleton.mp v]
  exact ⟨⟨_,_,_,_,_,l,rfl⟩,inc⟩

theorem chargeStrict (a : Adm k G) (hk : 2 ≤ k)
    (sub : I ⊆ branches G) (closed : Shut G I) (n : I.Nonempty) :
    ∃ C, LinkedSet G I C ∧ 9*(∑ B ∈ I, B.card) < 3*(I.biUnion near).card + I.card + 2*C.card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases con : Linked I
    · have m := incidences a hk I sub (I.biUnion near)
        (fun _ h => subset_biUnion_of_mem near h) n
      have bound : ∑ B ∈ I, 3*B.card ≤ ∑ B ∈ I, (near B).card := by
        apply sum_le_sum
        intro B h
        have b := branchMem.mp (sub h)
        exact (branchCount a b.conn b.sub (small a b hk).1.le).2.2
      rw [← mul_sum] at bound
      obtain ⟨C,p,z⟩ := chooseLinks a sub closed con
      exact ⟨C,p,by omega⟩
    unfold Linked at con
    push Not at con
    obtain ⟨L,s,l,ne,sep⟩ := con
    have diff : I \ (I \ L) = L := by ext; simp; grind
    have smallL : L ⊂ I := ⟨s,fun h => ne (Subset.antisymm s h)⟩
    have smallR : I \ L ⊂ I := by
      obtain ⟨B,b⟩ := l
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (s b))).2 b⟩
    obtain ⟨C,y,c⟩ := ih L smallL (s.trans sub) (shutPart a sub closed s sep) l
    obtain ⟨E,z,e⟩ := ih _ smallR (sdiff_subset.trans sub)
      (shutPart a sub closed sdiff_subset (by rw [diff];exact sep.symm)) (sdiff_nonempty.mpr smallL.2)
    have d : Disjoint C E := by
      apply disjoint_left.mpr
      intro K i j
      have pos : 0 < K.card := by have := ksize a (y K i).1;omega
      obtain ⟨f,m⟩ := card_pos.mp pos
      obtain ⟨B,b,v⟩ := mem_biUnion.mp ((z K j).2 m)
      obtain ⟨r,o⟩ := mem_sdiff.mp b
      exact disjoint_left.mp (disjointEdges a (s.trans sub) (branchMem.mp (sub r)) o) v ((y K i).2 m)
    refine ⟨C ∪ E,?_,?_⟩
    · intro K i
      rcases mem_union.mp i with m|m
      · exact ⟨(y K m).1,(y K m).2.trans (biUnion_subset_biUnion_of_subset_left id s)⟩
      exact ⟨(z K m).1,(z K m).2.trans (biUnion_subset_biUnion_of_subset_left id sdiff_subset)⟩
    have eq : I.biUnion near = L.biUnion near ∪ (I \ L).biUnion near := by
      rw [← union_biUnion,union_sdiff_of_subset s]
    have total := sum_sdiff s (f := fun B => B.card)
    have count := card_sdiff_add_card_eq_card s
    rw [eq,card_union_of_disjoint sep,card_union_of_disjoint d]
    omega


theorem strictCore (a : Adm k G) (hk : 12 ≤ k) (six : 6 ∣ k) (no : NoSix G) (n : G.Nonempty) :
    11*G.card < 4*(pairs G 4).card := by
  have p2 := monoPairs (G:=G) (F:=G) Subset.rfl (show 2 ≤ 4 by decide)
  have p3 := monoPairs (G:=G) (F:=G) Subset.rfl (show 3 ≤ 4 by decide)
  by_cases all : pairs G 4 ⊆ pairs G 2
  case neg =>
    have b := theorem61 a hk six no
    have u := card_sdiff_add_card_eq_card p2
    have e := card_pos.mpr (sdiff_nonempty.mpr all)
    have w := card_le_card (sdiff_subset_sdiff p3 (Subset.rfl : pairs G 2 ⊆ pairs G 2))
    omega
  rw [short] at all p2
  have closed : Shut G (branches G) := by
    intro p _ m
    obtain ⟨pc,e,h,v⟩ := sh.mp m
    obtain ⟨B,b,u⟩ := componentExists a h
    exact ⟨B,branchMem.mpr b,sh.mpr ⟨pc,e,u,v⟩⟩
  have nb : (branches G).Nonempty := by
    obtain ⟨e,r⟩ := n
    obtain ⟨B,b,_⟩ := componentExists a r
    exact ⟨B,branchMem.mpr b⟩
  obtain ⟨C,h,c⟩ := chargeStrict a (by omega) Subset.rfl closed nb
  have sub : G ⊆ (branches G).biUnion id := by
    intro e r
    obtain ⟨B,u,v⟩ := componentExists a r
    exact mem_biUnion.mpr ⟨B,branchMem.mpr u,v⟩
  have le : G.card ≤ ∑ B ∈ branches G, B.card := (card_le_card sub).trans card_biUnion_le
  have ns : (branches G).biUnion near ⊆ near G :=
    biUnion_subset.mpr (fun B u => nearMono (branchMem.mp u).sub)
  have v := fun K i => allLinks a hk no all (h K i).1
  have d : (C : Set (Fam α)).PairwiseDisjoint gaps := by
    intro K i J j diff
    exact disjoint_left.mpr fun p u w => diff (unique3 a hk no ((v K i).2 p u).1 ((v J j).2 p w).1)
  have z : C.biUnion gaps ⊆ near G \ shadow G := by
    intro p m
    obtain ⟨K,i,u⟩ := mem_biUnion.mp m
    obtain ⟨x,o⟩ := (v K i).2 p u
    exact mem_sdiff.mpr ⟨all (memPairs.mpr ⟨3,by decide,x.pc,K,x.sub,x.tight,x.size,x.pin⟩),o⟩
  have zc := card_le_card z
  rw [card_biUnion d,sum_congr rfl (fun K i => (v K i).1),sum_const,smul_eq_mul] at zc
  have nn := card_le_card ns
  have eq := card_sdiff_add_card_eq_card (shNear a.1)
  have shad := (global a (by omega) n).1
  have l := card_le_card p2
  omega

end
end BES.Templates
end
