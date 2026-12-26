module
public import TemplateClosure
public import Theorem51
@[expose] public section
/-! Strictness of the finite upper bound when the coefficient is 3/16.
    The two forests are the same as in Section 5. -/
namespace BES.Templates
open Finset Block TypeA TypeB LinkCount Growth
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G : Fam α} {k : ℕ}

theorem strict51 (a : Adm k G) (hk : 8 ≤ k) (ev : Even k) (ne : G.Nonempty) :
    8*G.card < 3*(pairs G (k/2)).card := by
  obtain ⟨C,h,cost⟩ := Charge.cost a (by omega)
  let A := C.filter (Qualifies G)
  let B := C.filter fun K => ¬ Qualifies G K
  have ha : ∀ K ∈ A, Qualifies G K := fun _ m => (mem_filter.mp m).2
  have hb : ∀ K ∈ B, TypeBLink G K := fun K m =>
    ⟨h K (mem_filter.mp m).1,(mem_filter.mp m).2⟩
  obtain ⟨F,M,W,_,d,_⟩ := lemma57 a hk ev B hb
  have c : A.card + B.card = C.card := card_filter_add_card_filter_not (Qualifies G)
  let P := pairs G (k/2)
  have shn := shNear a.1
  have np : near G ⊆ P := by
    rw [← short]
    intro p h
    obtain ⟨j,l,w⟩ := memPairs.mp h
    exact memPairs.mpr ⟨j,by omega,w⟩
  by_cases empty : P ⊆ shadow G
  · have eq := closedShadow a hk ev empty
    have := card_le_card (shn.trans np)
    have := card_pos.mpr ne
    change 8*G.card < 3*P.card
    omega
  have n := sdiff_nonempty.mpr empty
  have av : ∀ H ∈ A, gaps H ⊆ P \ shadow G := by
    intro H h p m
    obtain ⟨B,D,X,Y,q,E,l,_,rfl,_,_,_,out⟩ := ha H h
    obtain ⟨sub,t,c⟩ := Reserve.kernel a hk l
    obtain ⟨v,pc⟩ := mem_powersetCard.mp (mem_sdiff.mp m).1
    exact mem_sdiff.mpr ⟨memPairs.mpr ⟨_,by exact c.trans (by omega),pc,_,sub,t,rfl,v⟩,
      disjoint_left.mp out m⟩
  have ac := strictForest (paper55 a hk A ha).1 _ n av (by
    intro U m
    obtain ⟨_,_,_,_,_,_,l,x,rfl,_⟩ := ha U m
    exact (gapInfo a hk l x).2.1.ge)
  have bc : B.card ≤ (P \ near G).card := by
    apply forestCard (forestB a ev d)
    intro i h p m
    obtain ⟨q,l,neq⟩ := two (d.pair i h) p
    have t := d.piece i h p m q l neq
    have j := (d.size i h).2
    exact mem_sdiff.mpr ⟨memPairs.mpr ⟨(F i).card,by omega,t.left,_,t.sub,t.tight,rfl,t.pin⟩,d.far i h p m⟩
  have eq := card_sdiff_add_card_eq_card shn
  have eq' := card_sdiff_add_card_eq_card (shn.trans np)
  have eq'' := card_sdiff_add_card_eq_card np
  change 8*G.card < 3*P.card
  omega

end
end BES.Templates
end
