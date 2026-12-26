module
public import Statement
@[expose] public section
namespace BES.Construct
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {I J : Finset α} {X : α → Finset ℕ} {B : α → Fam ℕ} {i : α}

def vol {β : Type} (f : α → Finset β) (I : Finset α) := ∑ i ∈ I, (f i).card

def Thin (X : α → Finset ℕ) (I : Finset α) :=
  ∀ J ⊆ I, J.Nonempty → vol X J + 2 ≤ 2*J.card + (J.biUnion X).card

def Fits (X : α → Finset ℕ) (B : α → Fam ℕ) (I : Finset α) :=
  ∀ i ∈ I, B i ⊆ (X i).powersetCard 2

omit [DecidableEq α] in
lemma onePair (fit : Fits X B I) (s : J ⊆ I) (h : i ∈ I)
    (c : (X i ∩ J.biUnion X).card ≤ 2) :
    (B i ∩ J.biUnion B).card ≤ 1 := by
  have u : B i ∩ J.biUnion B ⊆ (X i ∩ J.biUnion X).powersetCard 2 := by
    intro p m
    obtain ⟨a,b⟩ := mem_inter.mp m
    obtain ⟨j,t,y⟩ := mem_biUnion.mp b
    obtain ⟨r,z⟩ := mem_powersetCard.mp (fit i h a)
    have w := (mem_powersetCard.mp (fit j (s t) y)).1
    exact mem_powersetCard.mpr ⟨subset_inter r (fun _ g => mem_biUnion.mpr ⟨j,t,w g⟩),z⟩
  have l := card_le_card u
  rw [card_powersetCard] at l
  exact l.trans ((Nat.choose_le_choose 2 c).trans (by decide))

lemma repeatBound (fit : Fits X B I) (thin : Thin X I) (ne : I.Nonempty) :
    vol B I + 1 ≤ I.card + (I.biUnion B).card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    let P := fun J : Finset α => J.Nonempty ∧ vol X J + 2 = 2*J.card + (J.biUnion X).card ∧
      vol B J + 1 ≤ J.card + (J.biUnion B).card
    obtain ⟨a,t⟩ := ne
    have p : P {a} := by simp [P,vol,add_comm]
    obtain ⟨J,m,mx⟩ := exists_max_image (I.powerset.filter P) card
      ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr t),p⟩⟩
    obtain ⟨s,n,e,b⟩ := mem_filter.mp m
    have u := mem_powerset.mp s
    by_cases eq : I = J
    · exact eq.symm ▸ b
    have d : Disjoint ((I \ J).biUnion B) (J.biUnion B) := by
      apply disjoint_left.mpr
      intro y v w
      obtain ⟨i,h,r⟩ := mem_biUnion.mp v
      obtain ⟨hi,ni⟩ := mem_sdiff.mp h
      have z := insert_subset hi u
      have l := thin _ z (insert_nonempty _ _)
      have qc := card_insert_of_notMem ni
      have tx : vol X (insert i J) = (X i).card + vol X J := sum_insert ni
      have tb : vol B (insert i J) = (B i).card + vol B J := sum_insert ni
      rw [biUnion_insert,tx,qc] at l
      have ix := card_union_add_card_inter (X i) (J.biUnion X)
      have ib := card_union_add_card_inter (B i) (J.biUnion B)
      have ub := onePair fit u hi (by omega)
      have lb : 2 ≤ (X i ∩ J.biUnion X).card := by
        obtain ⟨j,f,g⟩ := mem_biUnion.mp w
        obtain ⟨o,c⟩ := mem_powersetCard.mp (fit i hi r)
        have q := (mem_powersetCard.mp (fit j (u f) g)).1
        exact c.ge.trans (card_le_card (subset_inter o (fun _ hy => mem_biUnion.mpr ⟨j,f,q hy⟩)))
      have step : P (insert i J) := by
        refine ⟨insert_nonempty _ _,?_,?_⟩
        · rw [biUnion_insert,tx,qc];omega
        rw [biUnion_insert,tb,qc];omega
      have := mx _ (mem_filter.mpr ⟨mem_powerset.mpr z,step⟩)
      omega
    have f : I \ J ⊆ I := sdiff_subset
    have l := card_le_card u
    have c := card_sdiff_of_subset u
    have r := card_pos.mpr n
    have v : (I \ J).Nonempty := sdiff_nonempty.mpr (fun h => eq (Subset.antisymm h u))
    have y := ih _ ⟨f,fun h => by have := card_le_card h;omega⟩
      (fun _ h => fit _ (f h)) (fun _ h => thin _ (h.trans f)) v
    have j : vol B (I \ J) + vol B J = vol B I := sum_sdiff u
    have g := card_union_of_disjoint d
    rw [← union_biUnion,sdiff_union_of_subset u] at g
    omega

end
end BES.Construct
end
