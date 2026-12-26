module
public import SixCharge
@[expose] public section
namespace BES.Six
open Finset Block Chains Reserve TypeA TypeB Incidence Growth GlobalCount Charge LinkCount
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}
variable {C I L : Finset (Fam α)} {M P U Z H E : Fam α}

lemma monoPairs (s : F ⊆ G) {i j : ℕ} (l : i ≤ j) : pairs F i ⊆ pairs G j := by
  intro p m
  obtain ⟨r,u,pc,W,w,t,c,v⟩ := memPairs.mp m
  exact memPairs.mpr ⟨r,u.trans l,pc,W,w.trans s,t,c,v⟩

lemma near3 : near G ⊆ pairs G 3 := by rw [← short];exact monoPairs Subset.rfl (by decide)

lemma Nested.four (m : Nested G p) : Witness G p 4 := by
  obtain ⟨_,F,A,s,u,t,_,c,_,pc,v⟩ := m
  exact ⟨pc,F,s.trans u,t,c,v⟩

theorem precise61 (a : Adm k G) (hk : 12 ≤ k) (six : 6 ∣ k) (no : NoSix G) :
    ∃ M : Fam α, (∀ p ∈ M, Nested G p) ∧
      11*G.card ≤ 3*(near G).card + (pairs G 3).card + M.card := by
  rcases G.eq_empty_or_nonempty with rfl|n
  · exact ⟨∅,by simp,by simp⟩
  have closed : Shut G (branches G) := by
    intro p _ m
    obtain ⟨pc,e,h,v⟩ := sh.mp m
    obtain ⟨B,b,u⟩ := componentExists a h
    exact ⟨B,branchMem.mpr b,sh.mpr ⟨pc,e,u,v⟩⟩
  obtain ⟨Z,C,h,c⟩ := chargeSix a hk no Subset.rfl closed
  obtain ⟨M,l,m⟩ := countTiles a hk six (fun K u => (h.2 K u).2)
  refine ⟨M,m,?_⟩
  have sub : G ⊆ (branches G).biUnion id := by
    intro e r
    obtain ⟨B,u,v⟩ := componentExists a r
    exact mem_biUnion.mpr ⟨B,branchMem.mpr u,v⟩
  have le : G.card ≤ ∑ B ∈ branches G, B.card := (card_le_card sub).trans card_biUnion_le
  have ns : (branches G).biUnion near ⊆ near G :=
    biUnion_subset.mpr (fun B u => nearMono (branchMem.mp u).sub)
  have zz : Z ⊆ pairs G 3 \ shadow G := by
    intro p u
    obtain ⟨o,r⟩ := h.1 p u
    refine mem_sdiff.mpr ⟨?_,o⟩
    rcases r with ⟨K,_,y⟩|⟨i,_⟩
    · exact memPairs.mpr ⟨3,le_rfl,y.pc,K,y.sub,y.tight,y.size,y.pin⟩
    exact near3 (ns i)
  have zc := card_le_card zz
  have nn := card_le_card ns
  have eq := card_sdiff_add_card_eq_card ((shNear a.1).trans near3)
  have shad := (global a (by omega) n).1
  omega

theorem theorem61 (a : Adm k G) (hk : 12 ≤ k) (six : 6 ∣ k) (no : NoSix G) :
    11*G.card ≤ 4*(pairs G 2).card + (pairs G 3 \ pairs G 2).card +
      (pairs G 4 \ pairs G 2).card := by
  obtain ⟨M,m,c⟩ := precise61 a hk six no
  rw [short]
  have s : M ⊆ pairs G 4 \ near G := fun p h =>
    mem_sdiff.mpr ⟨memPairs.mpr ⟨4,le_rfl,(m p h).four⟩,(m p h).1⟩
  have := card_le_card s
  have := card_sdiff_add_card_eq_card (near3 (G:=G))
  omega
#print axioms forest
#print axioms chargeSix
#print axioms precise61
#print axioms theorem61
end BES.Six
end
