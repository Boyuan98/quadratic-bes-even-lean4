import IndependentSpec
import TemplateAll
namespace Independent
open Finset Filter Topology BES BES.Construct
open scoped Classical

variable {α : Type} [DecidableEq α] {k : ℕ}

theorem equivalent (E : Finset (Finset α)) : vertexTest k E ↔ Avoid k E := by
  constructor
  · rintro ⟨tr,h⟩
    refine ⟨tr,fun S s y => ?_⟩
    by_contra! a
    have c := h (V S) (by omega)
    have t : S ⊆ E.filter (fun e => e ⊆ V S) :=
      fun _ z => mem_filter.mpr ⟨s z,Block.edgeV z⟩
    have u := card_le_card t
    omega
  · rintro ⟨tr,h⟩
    refine ⟨tr,fun U u => ?_⟩
    by_contra! a
    obtain ⟨S,s,y⟩ := exists_subset_card_eq a
    have l := h S (s.trans (filter_subset _ _)) y
    have t : V S ⊆ U := by
      intro x hx
      obtain ⟨e,m,v⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp (s m)).2 v
    have b := card_le_card t
    omega

theorem relabel {β : Type} [DecidableEq β] (e : α ≃ β) :
    sizes α k ⊆ sizes β k := by
  rintro s ⟨E,b,rfl⟩
  exact ⟨warp e E,(equivalent _).mpr (warpAvoid e.injective.injOn ((equivalent _).mp b)),
    warpCard e.injective.injOn⟩

theorem arbitraryVertices [Fintype α] (hk : 2 ≤ k) :
    IsGreatest (sizes α k) (extremum (Fintype.card α) (Avoid k)) := by
  let e := Fintype.equivFin α
  rw [show sizes α k = sizes (Fin (Fintype.card α)) k from
      Set.Subset.antisymm (relabel e) (relabel e.symm)]
  have h := greatest (Fintype.card α) k (by omega)
  rw [paperMax_eq] at h
  constructor
  · obtain ⟨E,w,b,c⟩ := h.1
    exact ⟨E,(equivalent _).mpr ⟨w,fun S s y => by rw [y]; exact b S s y⟩,c⟩
  · rintro _ ⟨E,a,rfl⟩
    obtain ⟨w,b⟩ := (equivalent E).mp a
    exact h.2 ⟨E,w,fun S s y => by simpa only [y,V] using b S s y,rfl⟩

theorem totals (k : ℕ) : total Rec.f k = D k := by
  rw [sumD]
  unfold total
  symm
  apply sum_bij (fun j _ => j+1)
  · intro j hj
    rw [mem_range] at hj
    rw [mem_Icc]
    omega
  · intro i _ j _ y
    omega
  · intro i hi
    rw [mem_Icc] at hi
    exact ⟨i-1,mem_range.mpr (by omega),by omega⟩
  exact fun _ _ => rfl

theorem verified : conclusions := by
  have h := Rec.satisfies
  refine ⟨Rec.f,⟨⟨h.empty,h.sentinel,h.first,h.step⟩,piBES,?_,piTwo,piFour,piSix,
    ?_,?_,fun _ _ a b => strictTwelve a b,multiplesLimit,?_⟩,?_⟩
  · intro k hk
    exact ⟨fun n => extremum n (Avoid k),fun _ _ _ => arbitraryVertices hk,(theorem21 hk).1⟩
  · intro k hk e
    rw [totals]
    exact branches11 k hk (even_iff_two_dvd.mpr e)
  · intro m hm
    rw [totals]
    exact ⟨error12 hm,corollary12Rate hm⟩
  · intro x
    simpa only [even_iff_two_dvd] using corollary12 x
  · rintro G ⟨⟨a,b,c,d⟩,_⟩
    exact Rec.unique ⟨a,b,c,d⟩

#check @equivalent
#print axioms equivalent
#check @arbitraryVertices
#print axioms arbitraryVertices
#print verified
#print axioms verified

theorem placeCount (i : ℕ) : places i = BES.M i := by
  unfold places BES.M
  rw [Nat.choose_two_right,show 2*i+3-1=2*i+2 by omega,
      show (2*i+3)*(2*i+2) = (2*i*i+5*i+3)*2 by ring,Nat.mul_div_cancel _ (by decide : 0<2)]
  omega

lemma shift (j : ℕ) (z : ℕ → ℤ) :
    ∑ h ∈ Icc 1 j, z h = ∑ t ∈ range j, z (t+1) := by
  symm
  apply sum_bij (fun t _ => t+1)
  · intro t ht
    rw [mem_range] at ht
    rw [mem_Icc]
    omega
  · intro i _ k _ eq
    omega
  · intro i hi
    rw [mem_Icc] at hi
    exact ⟨i-1,mem_range.mpr (by omega),by omega⟩
  exact fun _ _ => rfl

theorem sameCounts (v : ℕ → ℤ × ℤ) : signed v ↔ BES.Revision.counts v := by
  unfold signed BES.Revision.counts
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun _ => ?_
  dsimp only
  rw [shift,shift]
  simp only [BES.Revision.contribution,placeCount,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]

theorem revisedVerified : revised := by
  refine ⟨BES.Revision.columns,⟨(sameCounts _).mpr BES.Revision.actualCounts,?_,?_⟩,
    fun _ y => BES.Revision.countsUnique ((sameCounts _).mp y.1)⟩
  · rintro F ⟨a,b,c,d⟩ j
    obtain rfl := Rec.unique (F:=F) ⟨a,b,c,d⟩
    rfl
  intro k hk e
  refine ⟨fun n => extremum n (Avoid k),fun _ _ _ => arbitraryVertices (by omega),?_⟩
  have eq : (∑ j ∈ Icc 1 (k/4), (BES.Revision.columns j).2) = (D k:ℤ) := by
    rw [← totals k,total,Nat.cast_sum]
    rfl
  dsimp only
  rw [eq,Int.cast_natCast]
  exact BES.Revision.revisedLimit k hk (even_iff_two_dvd.mpr e)

#print axioms placeCount
#print axioms shift
#print axioms sameCounts
#print revisedVerified
#print axioms revisedVerified

theorem admissibleIff (hk : 2 ≤ k) (E : Finset (Finset ℕ)) :
    admissible k E ↔ Adm k E := by
  constructor
  · rintro ⟨h,t⟩
    obtain ⟨u,b⟩ := (equivalent E).mp h
    refine ⟨u,fun S s n v => ⟨?_,b S s⟩⟩
    rcases v.eq_or_lt with d|d
    · exact le_trans (by omega) (b S s d)
    by_contra! l
    have q := t S.card (card_pos.mpr n) d (V S) (by omega)
    have inc : S ⊆ E.filter (fun e => e ⊆ V S) :=
      fun _ z => mem_filter.mpr ⟨s z,Block.edgeV z⟩
    exact q.not_ge (card_le_card inc)
  intro h
  refine ⟨(equivalent E).mpr (avoid_of_adm h (by omega)),?_⟩
  intro j l d U u
  by_contra! a
  obtain ⟨S,s,y⟩ := exists_subset_card_eq a
  have lo := (h.2 S (s.trans (filter_subset _ _)) (card_pos.mp (by omega)) (by omega)).1
  have sub : V S ⊆ U := by
    intro x hx
    obtain ⟨e,m,v⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (s m)).2 v
  have := card_le_card sub
  omega

theorem supportEq {E : Finset (Finset ℕ)} (a : Adm k E) :
    required k E = pairs E (k/2) := by
  ext p
  rw [required,mem_filter,pairsIffConfig a (by omega)]
  constructor
  · exact fun ⟨h,t⟩ => ⟨(mem_powersetCard.mp h).2,t⟩
  rintro ⟨c,S,s,n,v,h⟩
  have m := (pair_criterion a s n (by omega) p).mp h
  exact ⟨mem_powersetCard.mpr ⟨m.2.trans (monoV s),c⟩,S,s,n,v,h⟩

theorem possibleIff (hk : 2 ≤ k) (e p : ℕ) :
    possible k e p ↔ Templates.feasible k e p := by
  constructor
  · rintro ⟨E,h,n,x,y⟩
    have a := (admissibleIff hk E).mp h
    rw [supportEq a] at y
    exact ⟨E,a,n,x,y⟩
  rintro ⟨E,a,n,x,y⟩
  exact ⟨E,(admissibleIff hk E).mpr a,n,x,by rw [supportEq a,y]⟩

theorem templatesVerified : finiteTemplates := by
  have h := Rec.satisfies
  refine ⟨Rec.f,⟨⟨h.empty,h.sentinel,h.first,h.step⟩,?_⟩,?_⟩
  swap
  · rintro G ⟨⟨a,b,c,d⟩,_⟩
    exact Rec.unique ⟨a,b,c,d⟩
  intro k hk
  refine ⟨fun n => extremum n (Avoid k),fun _ _ _ => arbitraryVertices hk,?_⟩
  obtain ⟨lim,sup,att,loss,grow,sizesAt⟩ := Templates.allFacts hk
  have same : Tendsto (density k) atTop (𝓝 (Independent.limitValue Rec.f k)) := by
    rw [Independent.limitValue,totals]
    exact lim
  have eq := tendsto_nhds_unique same (theorem21 hk).1
  have sets : values k = Templates.ratios k := by
    ext x
    simp only [values,Templates.ratios,Set.mem_ofPred_eq,possibleIff hk]
  have pr : primitive Rec.f k = Templates.counts k := by
    rw [primitive,totals];rfl
  refine ⟨same,?_⟩
  rw [eq,sets,pr]
  refine ⟨sup,att,?_,?_,fun e p => ?_⟩
  · exact fun e p h x => loss e p ((possibleIff hk e p).mp h) x
  · exact fun E P f => grow E P (fun i => (possibleIff hk _ _).mp (f i))
  rw [possibleIff hk]
  exact sizesAt e p

#print axioms admissibleIff
#print axioms supportEq
#print axioms possibleIff
#print templatesVerified
#print axioms templatesVerified

end Independent
