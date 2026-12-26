module
public import ForestB
public import GlobalCount
@[expose] public section
namespace BES.LinkCount
open Finset Block TypeA TypeB
variable {α ι : Type} [DecidableEq α] {G : Fam α} {k : ℕ}

lemma memPairs {p : Finset α} {r : ℕ} :
    p ∈ pairs G r ↔ ∃ j ≤ r, Witness G p j := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨j,_,c,S,s,_,_,m⟩ := h
  exact mem_powersetCard.mpr ⟨m.trans (monoV s),c⟩

lemma short : pairs G 2 = near G := by
  ext p
  rw [memPairs,nr]
  constructor
  · rintro ⟨j,l,w⟩
    have copy := w
    obtain ⟨_,S,_,t,e,_⟩ := copy
    have pos := card_pos.mpr t.1
    rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
    · exact .inl w
    · exact .inr w
  rintro (w|w)
  · exact ⟨1,by decide,w⟩
  · exact ⟨2,le_rfl,w⟩

theorem fromLinks [DecidableEq ι] (a : Adm k G) (hk : 8 ≤ k) (ev : Even k)
    {A : Finset (Fam α)} (ha : ∀ F ∈ A, Qualifies G F)
    {I : Finset ι} {F K M : ι → Fam α} {W : ι → Finset (Fam α)}
    (hb : Marks G k I F K M W)
    (cost : 8*G.card + ((near G) \ shadow G).card ≤ 3*(near G).card + A.card + I.card) :
    8*G.card + ((pairs G (k/2)) \ pairs G 2).card ≤ 3*(pairs G (k/2)).card := by
  classical
  let P := pairs G (k/2)
  have shn := shNear a.1
  have np : near G ⊆ P := by
    rw [← short]
    intro p h
    obtain ⟨j,l,w⟩ := memPairs.mp h
    exact memPairs.mpr ⟨j,by omega,w⟩
  have av : ∀ H ∈ A, gaps H ⊆ P \ shadow G := by
    intro H h p m
    obtain ⟨B,D,X,Y,q,E,l,_,rfl,_,_,_,out⟩ := ha H h
    obtain ⟨sub,t,c⟩ := Reserve.kernel a hk l
    obtain ⟨v,pc⟩ := mem_powersetCard.mp (mem_sdiff.mp m).1
    exact mem_sdiff.mpr ⟨memPairs.mpr ⟨_,by exact c.trans (by omega),pc,_,sub,t,rfl,v⟩,
      disjoint_left.mp out m⟩
  have bv : ∀ i ∈ I, M i ⊆ P \ near G := by
    intro i h p m
    obtain ⟨q,n,d⟩ := two (hb.pair i h) p
    have t := hb.piece i h p m q n d
    have l := (hb.size i h).2
    exact mem_sdiff.mpr ⟨memPairs.mpr ⟨(F i).card,by omega,t.left,_,t.sub,t.tight,rfl,t.pin⟩,
      hb.far i h p m⟩
  have ac := forestCard (paper55 a hk A ha).1 _ av
  have bc := forestCard (forestB a ev hb) _ bv
  have eq := card_sdiff_add_card_eq_card shn
  have eq' := card_sdiff_add_card_eq_card (shn.trans np)
  have eq'' := card_sdiff_add_card_eq_card np
  rw [short]
  change 8*G.card + (P \ near G).card ≤ 3*P.card
  omega
#print axioms fromLinks
end BES.LinkCount
end
