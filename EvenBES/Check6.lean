import Paper
open BES Filter Topology
variable {α : Type} [DecidableEq α] {H : Fam α} {k : ℕ}

theorem check61 (hk : 12 ≤ k) (d : 6 ∣ k) (a : Adm k H)
    (free : ∀ S ⊆ H, Tight S → S.card ≠ 6) :
    11 * H.card ≤ 4 * (pairs H 2).card + (pairs H 3 \ pairs H 2).card +
    (pairs H 4 \ pairs H 2).card :=
  Six.theorem61 a hk d free

theorem checkNested (hk : 12 ≤ k) (d : 6 ∣ k) (a : Adm k H)
    (free : ∀ S ⊆ H, Tight S → S.card ≠ 6) :
    ∃ M : Fam α, (∀ p ∈ M, p ∉ pairs H 2 ∧ p.card = 2 ∧
       ∃ F A : Fam α, F ⊂ A ∧ A ⊆ H ∧ Tight F ∧ Tight A ∧ F.card = 4 ∧
       (A.card = 5 ∨ A.card = 7) ∧ p ⊆ V F ∧ p ⊆ V A) ∧
       11 * H.card ≤ 4 * (pairs H 2).card + (pairs H 3 \ pairs H 2).card + M.card := by
  obtain ⟨M,h,z⟩ := Six.precise61 a hk d free
  refine ⟨M,?_,?_⟩
  · intro p m
    obtain ⟨out,F,A,s,u,t,w,c,g,pc,v⟩ := h p m
    rw [LinkCount.short]
    exact ⟨out,pc,F,A,⟨s,fun r => by have := Finset.card_le_card r;omega⟩,u,t,w,c,g,v,v.trans (monoV s)⟩
  rw [LinkCount.short]
  have := Finset.card_sdiff_add_card_eq_card (Six.near3 (G:=H))
  omega

theorem check62 (m : ℕ) (hm : 2 ≤ m) (a : Adm (6*m) H) :
    11 * H.card ≤ 4 * (V H).card.choose 2 :=
  Six.theorem62 a hm

theorem checkPi62 (m : ℕ) (hm : 2 ≤ m) :
    Tendsto (density (6*m)) atTop (𝓝 (piBES (6*m))) ∧ piBES (6*m) ≤ 2/11 :=
  ⟨(theorem21 (by omega)).1,theorem62 hm⟩

#check @check61
#check @checkNested
#check @check62
#check @checkPi62
#print axioms check61
#print axioms checkNested
#print axioms check62
#print axioms checkPi62
