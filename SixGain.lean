module
public import SixLoss
@[expose] public section
namespace BES.Six
open Finset Block Chains Reserve TypeA TypeB Incidence Growth GlobalCount Charge LinkCount
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}
variable {C I L : Finset (Fam α)} {M P U Z H E : Fam α}
open External
variable {m n i j r d : ℕ} {b : Pack α} {D₁ D₂ : Finset (Pack α)}

noncomputable def score (G M P : Fam α) :=
  3*(P ∪ near G).card + (P ∪ pairs G 3).card + (M \ P).card

lemma increase (C D L N : Fam α) :
    (D ∪ L ∪ N).card + C.card ≤
    (C ∪ (D ∪ L) ∪ N).card + (C ∩ (D ∪ N)).card + (C ∩ L).card := by
  have inc : C ∩ (D ∪ L ∪ N) ⊆ C ∩ (D ∪ N) ∪ (C ∩ L) := by
    intro p m
    simp only [mem_union,mem_inter] at *
    tauto
  have x := (card_le_card inc).trans (card_union_le _ _)
  have e := card_union_add_card_inter C (D ∪ L ∪ N)
  rw [union_assoc C (D ∪ L) N]
  omega

lemma gain (a : Adm (6*m) H) (h : Best m H b) (s : G ⊆ H \ b.B)
    (marks : ∀ p ∈ M, Nested G p) (ds : D ⊆ shadow (H \ b.B)) :
    score G M (D ∪ P) + 66*b.a + toll m ≤
      score G M (region b ∪ (D ∪ P)) + 4*(region b ∩ P).card := by
  let N := region b ∩ (D ∪ near G)
  let T := region b ∩ (D ∪ pairs G 3)
  let J := region b ∩ (M \ D)
  have inc : N ⊆ T := inter_subset_inter Subset.rfl (union_subset_union Subset.rfl near3)
  have dis : Disjoint N J := by
    apply disjoint_left.mpr
    intro p u v
    obtain ⟨i,j⟩ := mem_sdiff.mp (mem_inter.mp v).2
    exact (marks p i).1 ((mem_union.mp (mem_inter.mp u).2).resolve_left j)
  have ns : N ⊆ near (H \ b.B) :=
    inter_subset_right.trans (union_subset (ds.trans (shNear (restricted a sdiff_subset).1)) (nearMono s))
  have tr : ∀ p ∈ T, p ∉ N → Witness (H \ b.B) p 3 := by
    intro p i n
    obtain ⟨u,v⟩ := mem_inter.mp i
    have x := (mem_union.mp v).resolve_left (fun y => n (mem_inter.mpr ⟨u,mem_union_left _ y⟩))
    obtain ⟨pc,F,t,w,c,z⟩ := nearOrThree x (fun y => n (mem_inter.mpr ⟨u,mem_union_right _ y⟩))
    exact ⟨pc,F,t.trans s,w,c,z⟩
  have l := loss a h s (show N ⊆ region b from inter_subset_left)
    (show T ⊆ region b from inter_subset_left) (show J ⊆ region b from inter_subset_left)
    inc dis ns tr (fun p y => marks p (mem_sdiff.mp (mem_inter.mp y).2).1)
  have u := increase (region b) D P (near G)
  have v := increase (region b) D P (pairs G 3)
  have sub : M \ (D ∪ P) ⊆ M \ (region b ∪ (D ∪ P)) ∪ J := by
    intro p y
    simp only [J,mem_sdiff,mem_inter,mem_union] at *
    tauto
  have w := (card_le_card sub).trans (card_union_le _ _)
  unfold N T J at l
  unfold J at w
  unfold score
  omega

lemma finalScore (s : G ⊆ H) (p : P ⊆ allP H) (mk : ∀ q ∈ M, Nested G q) :
    score G M P ≤ 4*(allP H).card := by
  have y : pairs G 3 ⊆ allP H := (show pairs G 3 ⊆ allP G from filter_subset _ _).trans (allMono s)
  have z : M ⊆ allP H := by
    intro q m
    obtain ⟨pc,F,u,_,_,v⟩ := (mk q m).four
    exact mem_powersetCard.mpr ⟨v.trans (monoV (u.trans s)),pc⟩
  have d : Disjoint (P ∪ near G) (M \ P) := by
    apply disjoint_left.mpr
    intro q i j
    obtain ⟨m,n⟩ := mem_sdiff.mp j
    exact (mk q m).1 ((mem_union.mp i).resolve_left n)
  have x := card_le_card (union_subset (union_subset p (near3.trans y)) (sdiff_subset.trans z :
      M \ P ⊆ allP H))
  rw [card_union_of_disjoint d] at x
  have := card_le_card (union_subset p y)
  unfold score
  omega
#print axioms gain
end BES.Six
end
