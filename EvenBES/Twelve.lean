module
public import Diamond
@[expose] public section
namespace BES.Twelve
open Finset Seeds Diamond Filter
open scoped Classical
variable {E J W S : System} {p X : Finset ℕ}
noncomputable def root := V E3
noncomputable def old := root.powersetCard 2
noncomputable def debt (E J : System) := pairs E 6 \ J
noncomputable def fuel (E J : System) := (debt E J).card + 6*(old \ J).card

structure State (E J : System) : Prop extends Good E J where
  rootEdges : E3 ⊆ E
  only : ∀ S ⊆ E, Tight S → S.card = 3 → S = E3
  cost : E.card + 2*fuel E J ≤ 31

lemma five : root.card = 5 := by decide +kernel
lemma rootT : Tight E3 := by
  exact ⟨card_pos.mp (by rw [three.2.1];decide),by rw [three.2.1]; exact five⟩

lemma start : State E3 J3 := by
  have u : pairs E3 6 ⊆ old := filter_subset _ _
  have v : debt E3 J3 ⊆ old \ J3 :=
    fun _ h => mem_sdiff.mpr ⟨u (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have c : (old \ J3).card = 2 := by
    rw [card_sdiff_of_subset (show J3 ⊆ old from seed.pairs),three.2.2]
    unfold old; rw [card_powersetCard,five]; decide
  have z := card_le_card v
  refine ⟨seed,Subset.rfl,fun A h _ e => eq_of_subset_of_card_le h
    (by rw [three.2.1,e]),?_⟩
  unfold fuel
  rw [three.2.1]
  omega

-- Only six new cross pairs can remain after spending a root pair.
noncomputable def extra (W : System) :=
  (root ∪ V W).powersetCard 2 \ (old ∪ (V W).powersetCard 2)

lemma rootInside (s : State E J) : root ⊆ V E := monoV s.rootEdges

lemma six (s : State E J) (d : Diamond.Add E J W p X) (m : p ∈ old) :
    (extra W).card = 6 := by
  have u := (mem_powersetCard.mp m).1
  have inter : root ∩ V W = p := by
    rw [d.support]
    apply Subset.antisymm _ (subset_inter u subset_union_left)
    intro i hi
    obtain ⟨l,r⟩ := mem_inter.mp hi
    exact (mem_union.mp r).resolve_right (disjoint_left.mp d.fresh (rootInside s l))
  have both : old ∩ (V W).powersetCard 2 = {p} := by
    apply Subset.antisymm
    · intro q h
      obtain ⟨l,r⟩ := mem_inter.mp h
      obtain ⟨v,c⟩ := mem_powersetCard.mp l
      have hq := subset_inter v (mem_powersetCard.mp r).1
      rw [inter] at hq
      exact mem_singleton.mpr (eq_of_subset_of_card_le hq (by rw [c,d.pc]))
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨m,mem_powersetCard.mpr
        ⟨by rw [d.support];exact subset_union_left,d.pc⟩⟩)
  have sub : old ∪ (V W).powersetCard 2 ⊆ (root ∪ V W).powersetCard 2 := by
    intro q h
    rcases mem_union.mp h with l|r
    · obtain ⟨v,c⟩ := mem_powersetCard.mp l
      exact mem_powersetCard.mpr ⟨v.trans subset_union_left,c⟩
    · obtain ⟨v,c⟩ := mem_powersetCard.mp r
      exact mem_powersetCard.mpr ⟨v.trans subset_union_right,c⟩
  have a := card_union_add_card_inter root (V W)
  rw [inter,d.pc,five,Diamond.four d] at a
  have b := card_union_add_card_inter old ((V W).powersetCard 2)
  rw [both,card_singleton,card_powersetCard,Diamond.four d] at b
  have oc : old.card = 10 := by unfold old; rw [card_powersetCard,five];decide
  rw [oc,show Nat.choose 4 2 = 6 by decide] at b
  unfold extra
  rw [card_sdiff_of_subset sub,card_powersetCard,show (root ∪ V W).card = 7 by omega,
    show Nat.choose 7 2 = 21 by decide]
  omega

lemma newDebt (s : State E J) (d : Diamond.Add E J W p X) :
    ∀ q ∈ debt (E ∪ W) (reserve J W),
    q ∈ (debt E J).erase p ∨ (p ∈ old ∧ q ∈ extra W) := by
  intro q h
  obtain ⟨m,n⟩ := mem_sdiff.mp h
  have nj : q ∉ J := fun z => n (mem_union_left _ z)
  have nw : q ∉ (V W).powersetCard 2 := fun z => n (mem_union_right _ z)
  have ne : q ≠ p := by
    intro e
    subst q
    exact nw (mem_powersetCard.mpr ⟨by rw [d.support];exact subset_union_left,d.pc⟩)
  obtain ⟨_,j,l,c,A,u,t,b,v⟩ := mem_filter.mp m
  have fromOld : ∀ B ⊆ E, Tight B → B.card ≤ 6 → q ⊆ V B → q ∈ (debt E J).erase p := by
    intro B a tb hq qb
    exact mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨qb.trans (monoV a),c⟩,B.card,hq,c,B,a,tb,rfl,qb⟩,nj⟩⟩
  by_cases e : A ⊆ E
  · exact .inl (fromOld A e t (by omega) v)
  have w : ¬ A ⊆ W := fun h => nw (mem_powersetCard.mpr ⟨v.trans (monoV h),c⟩)
  obtain ⟨B,y,tb,g,eq,co,pp,_⟩ := mixed s.toGood d u e w t
  have o := s.odd B y tb g
  have z := s.only B y tb (by omega)
  subst B
  by_cases inR : q ⊆ root
  · exact .inl (fromOld _ s.rootEdges rootT (by rw [three.2.1];decide) inR)
  have vu : V A = root ∪ V W := by rw [eq]; unfold V root; rw [union_biUnion];rfl
  rw [vu] at v
  exact .inr ⟨mem_powersetCard.mpr ⟨pp,d.pc⟩,mem_sdiff.mpr
    ⟨mem_powersetCard.mpr ⟨v,c⟩,fun m => (mem_union.mp m).elim
      (fun g => inR (mem_powersetCard.mp g).1) nw⟩⟩


lemma oldPairs (s : State E J) : old ⊆ pairs E 6 := by
  intro q m
  obtain ⟨u,c⟩ := mem_powersetCard.mp m
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨u.trans (rootInside s),c⟩,3,by decide,c,
    E3,s.rootEdges,rootT,three.2.1,u⟩

lemma survives (d : Diamond.Add E J W p X) (q : Finset ℕ) (oldQ : q ⊆ V E)
    (c : q.card = 2) (ne : q ≠ p) : q ∉ (V W).powersetCard 2 := by
  intro h
  have v := (mem_powersetCard.mp h).1
  rw [d.support] at v
  have u : q ⊆ p := fun _ hq => (mem_union.mp (v hq)).resolve_right
    (disjoint_left.mp d.fresh (oldQ hq))
  exact ne (eq_of_subset_of_card_le u (by rw [d.pc,c]))

lemma rootErase (s : State E J) (d : Diamond.Add E J W p X) :
    old \ reserve J W = (old \ J).erase p := by
  ext q
  constructor
  · intro h
    obtain ⟨l,r⟩ := mem_sdiff.mp h
    refine mem_erase.mpr ⟨?_,mem_sdiff.mpr ⟨l,fun x => r (mem_union_left _ x)⟩⟩
    intro e; subst q
    exact r (mem_union_right _ (mem_powersetCard.mpr ⟨by rw [d.support];exact subset_union_left,d.pc⟩))
  · intro h
    obtain ⟨ne,m⟩ := mem_erase.mp h
    obtain ⟨u,n⟩ := mem_sdiff.mp m
    obtain ⟨v,c⟩ := mem_powersetCard.mp u
    exact mem_sdiff.mpr ⟨u,fun r => (mem_union.mp r).elim n
      (survives d q (v.trans (rootInside s)) c ne)⟩

lemma keep (d : Diamond.Add E J W p X) :
    (debt E J).erase p ⊆ debt (E ∪ W) (reserve J W) := by
  intro q h
  obtain ⟨ne,m⟩ := mem_erase.mp h
  obtain ⟨u,n⟩ := mem_sdiff.mp m
  obtain ⟨v,j,lo,c,A,hA,t,e,y⟩ := mem_filter.mp u
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨pairsMono subset_union_left v,j,lo,c,A,
    hA.trans subset_union_left,t,e,y⟩,fun r => (mem_union.mp r).elim n
      (survives d q (mem_powersetCard.mp v).1 c ne)⟩

lemma outside (s : p ∈ old) (d : Diamond.Add E J W p X) {q : Finset ℕ}
    (m : q ∈ extra W) : ¬ q ⊆ V E := by
  intro u
  obtain ⟨v,n⟩ := mem_sdiff.mp m
  obtain ⟨l,c⟩ := mem_powersetCard.mp v
  apply n
  apply mem_union_left
  apply mem_powersetCard.mpr
  refine ⟨?_,c⟩
  intro i hi
  rcases mem_union.mp (l hi) with r|w
  · exact r
  rw [d.support] at w
  have ip := (mem_union.mp w).resolve_right (disjoint_left.mp d.fresh (u hi))
  exact (mem_powersetCard.mp s).1 ip

lemma payExtra (s : State E J) (d : Diamond.Add E J W p X) (m : p ∈ old) :
    extra W ⊆ debt (E ∪ W) (reserve J W) := by
  have sub := union_subset_union s.rootEdges (show W ⊆ W from Subset.rfl)
  have v : V (E3 ∪ W) = root ∪ V W := by unfold V root; rw [union_biUnion];rfl
  have c : (E3 ∪ W).card = 5 := by
    rw [card_union_of_disjoint (Disjoint.mono_left s.rootEdges (sep d)),three.2.1,d.size]
  have a := preserve s.toGood d
  have ne : (E3 ∪ W).Nonempty := card_pos.mp (by omega)
  have z := a.sparse _ sub ne
  have t : Tight (E3 ∪ W) := by
    have h : V (E3 ∪ W) ⊆ root ∪ X := by
      rw [v,d.support]
      exact union_subset subset_union_left (union_subset
        ((mem_powersetCard.mp m).1.trans subset_union_left) subset_union_right)
    have l := (card_le_card h).trans (card_union_le _ _)
    have f := five
    have b := d.xc
    exact ⟨ne,by omega⟩
  intro q h
  obtain ⟨y,n⟩ := mem_sdiff.mp h
  rw [← v] at y
  obtain ⟨u,r⟩ := mem_powersetCard.mp y
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨pairsMono sub y,5,by decide,r,E3 ∪ W,sub,t,c,u⟩,
    fun w => (mem_union.mp w).elim
      (fun l => outside m d h (mem_powersetCard.mp (s.pairs l)).1)
      (fun l => n (mem_union_right _ l))⟩

theorem fuelStep (s : State E J) (d : Diamond.Add E J W p X) (sp : p ∈ debt E J) :
    fuel (E ∪ W) (reserve J W) + 1 = fuel E J := by
  have f := newDebt s d
  have e := keep d
  unfold fuel
  rw [rootErase s d]
  by_cases m : p ∈ old
  · have eq : debt (E ∪ W) (reserve J W) = (debt E J).erase p ∪ extra W := by
      apply Subset.antisymm _ (union_subset e (payExtra s d m))
      exact fun q h => mem_union.mpr ((f q h).imp_right And.right)
    have sep' : Disjoint ((debt E J).erase p) (extra W) := by
      apply disjoint_left.mpr
      intro q h r
      have l := (mem_sdiff.mp (mem_erase.mp h).2).1
      exact outside m d r (mem_powersetCard.mp (mem_filter.mp l).1).1
    have y : p ∈ old \ J := mem_sdiff.mpr ⟨m,d.free⟩
    rw [eq,card_union_of_disjoint sep',six s d m,card_erase_of_mem sp,card_erase_of_mem y]
    have h := card_pos.mpr (show (old \ J).Nonempty from ⟨p,y⟩)
    have w := card_pos.mpr (show (debt E J).Nonempty from ⟨p,sp⟩)
    omega
  · have eq : debt (E ∪ W) (reserve J W) = (debt E J).erase p :=
      Subset.antisymm (fun q h => (f q h).resolve_right (fun x => m x.1)) e
    have n : p ∉ old \ J := fun h => m (mem_sdiff.mp h).1
    rw [eq,card_erase_of_mem sp,erase_eq_of_notMem n]
    have w := card_pos.mpr (show (debt E J).Nonempty from ⟨p,sp⟩)
    omega


theorem exactStart : E3.card + 2*fuel E3 J3 = 31 := by
  have eq : pairs E3 6 = old := Subset.antisymm (filter_subset _ _) (oldPairs start)
  have c : (old \ J3).card = 2 := by
    rw [card_sdiff_of_subset (show J3 ⊆ old from Diamond.seed.pairs),three.2.2]
    unfold old; rw [card_powersetCard,five]; decide
  unfold fuel debt
  rw [eq,c,three.2.1]

theorem close {E J : System} (s : State E J) (exactCost : E.card + 2*fuel E J = 31) :
    ∃ F L : System, State F L ∧ F.card = 31 ∧ L.card = 92 ∧ pairs F 6 ⊆ L := by
  rcases (debt E J).eq_empty_or_nonempty with e|⟨p,hp⟩
  · have inc : pairs E 6 ⊆ J := sdiff_eq_empty_iff_subset.mp e
    have y := (oldPairs s).trans inc
    have cost : fuel E J = 0 := by simp [fuel,e,sdiff_eq_empty_iff_subset.mpr y]
    have b := s.balance
    exact ⟨E,J,s,by omega,by omega,inc⟩
  obtain ⟨m,n⟩ := mem_sdiff.mp hp
  obtain ⟨v,c⟩ := mem_powersetCard.mp (mem_filter.mp m).1
  obtain ⟨W,X,d⟩ := make c v n
  have step := fuelStep s d hp
  have count := card_union_of_disjoint (sep d)
  have size := d.size
  have cost : (E ∪ W).card + 2*fuel (E ∪ W) (reserve J W) = 31 := by omega
  have next : State (E ∪ W) (reserve J W) := by
    refine ⟨preserve s.toGood d,s.rootEdges.trans subset_union_left,?_,cost.le⟩
    intro A h t b
    by_cases l : A ⊆ E
    · exact s.only A l t b
    have u : ¬ A ⊆ W := by intro w; have := card_le_card w; omega
    obtain ⟨_,_,_,g,_,z,_⟩ := mixed s.toGood d h l u t
    omega
  exact close next cost
termination_by fuel E J
decreasing_by omega

theorem finite12 :
    ∃ F L : System, Adm 12 F ∧ F.card = 31 ∧ L.card = 92 ∧ pairs F 6 ⊆ L := by
  obtain ⟨F,L,s,x,y,z⟩ := close start exactStart
  exact ⟨F,L,evenAdmissible s.toGood (by decide) ⟨6,rfl⟩,x,y,z⟩

theorem lower12 (pack : Packing 12) :
    (31:ℝ)/184 ≤ limsup (admDensity 12) atTop := by
  obtain ⟨F,L,a,c,b,h⟩ := finite12
  have n : F.Nonempty := card_pos.mp (by omega)
  have z : (0:ℝ) < (pairs F (12/2)).card := by exact_mod_cast nonemptyPairs (by decide) a n
  have w : ((pairs F (12/2)).card : ℝ) ≤ 92 := by exact_mod_cast (card_le_card h).trans b.le
  apply le_trans _ (pack F a n)
  rw [c,div_le_div_iff₀ (by norm_num : (0:ℝ)<184) (by linarith : (0:ℝ)<2*(pairs F (12/2)).card)]
  norm_num
  linarith

#print axioms six
#print axioms newDebt
#print axioms fuelStep
#print axioms exactStart
#print axioms close
#print axioms finite12
#print axioms lower12
end BES.Twelve
end
