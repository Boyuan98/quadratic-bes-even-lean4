module
public import Statement
@[expose] public section
namespace BES.Construct
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B E : Fam α} {X : Finset α} {i j k n m : ℕ}

def out (X : Finset α) (A : Fam α) := V A \ X

lemma outMono (s : S ⊆ T) : out X S ⊆ out X T :=
  fun _ h => mem_sdiff.mpr ⟨monoV s (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩

lemma outIns {e : Finset α} : out X (insert e T) = (e \ X) ∪ out X T := by
  ext; simp only [out,V,biUnion_insert,id_eq,mem_sdiff,mem_union]; tauto

lemma components (cross : ∀ e ∈ E, (e \ X).card ≤ 2)
    (wide : ∀ T ⊆ E, T.Nonempty → T.card ≤ m →
      T.card < (out X T).card ∧ ((out X T).card ≤ T.card+1 → T.card < m))
    (pos : 1 ≤ m) : E.card ≤ (out X E).card := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl|⟨e,he⟩
    · simp
    let P := fun T : Fam α => T.Nonempty ∧ T.card ≤ m ∧ (out X T).card ≤ T.card+1
    have f : P {e} := by
      refine ⟨singleton_nonempty _,by simpa using pos,?_⟩
      simpa [out,V] using cross e he
    obtain ⟨T,t,mx⟩ := exists_max_image (E.powerset.filter P) card
      ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr he),f⟩⟩
    obtain ⟨u,w,l,c⟩ := mem_filter.mp t
    have s := mem_powerset.mp u
    obtain ⟨a,b⟩ := wide T s w l
    have r := b c
    have d : Disjoint (out X T) (out X (E \ T)) := by
      apply disjoint_left.mpr
      intro x h v
      obtain ⟨y,z,q⟩ := mem_biUnion.mp (mem_sdiff.mp v).1
      obtain ⟨ye,yn⟩ := mem_sdiff.mp z
      have meet : 0 < ((y \ X) ∩ out X T).card :=
        card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨q,(mem_sdiff.mp v).2⟩,h⟩⟩
      have cy := cross _ ye
      have cy' := card_union_add_card_inter (y \ X) (out X T)
      have i := card_insert_of_notMem yn
      have g : P (insert y T) := by
        refine ⟨insert_nonempty _ _,by omega,?_⟩
        rw [outIns]
        omega
      have := mx _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ye s),g⟩)
      omega
    have n := card_pos.mpr w
    have o := card_le_card s
    have z := card_sdiff_of_subset s
    have ss : E \ T ⊂ E := ssubset_iff_of_subset sdiff_subset |>.mpr (by
      obtain ⟨x,h⟩ := w
      exact ⟨x,s h,fun y => (mem_sdiff.mp y).2 h⟩)
    have y := ih _ ss (fun _ h => cross _ (sdiff_subset h))
      (fun _ h => wide _ (h.trans sdiff_subset))
    have j := card_le_card (union_subset (outMono (X:=X) s)
      (outMono (show E \ T ⊆ E from sdiff_subset)))
    rw [card_union_of_disjoint d] at j
    omega

end
end BES.Construct
end
