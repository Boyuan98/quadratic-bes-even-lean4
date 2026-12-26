module
public import CopyBase
@[expose] public section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n r k j q : ℕ} {X p U W : Finset ℕ} {P : System}
variable {i z : Copy X n} {C S : Finset (Copy X n)}

lemma sendCopy (i z : Copy X n) : ∃ σ : Equiv.Perm (Fin n), act σ i = z := by
  obtain ⟨σ,e⟩ := Equiv.Perm.exists_extending_pair i z i.injective z.injective
  exact ⟨σ,Function.Embedding.ext e⟩

lemma sendPair (u : U ∈ (range n).powersetCard 2) (w : W ∈ (range n).powersetCard 2) :
    ∃ σ : Equiv.Perm (Fin n), U.image (permute σ) = W := by
  obtain ⟨a,c⟩ := mem_powersetCard.mp u
  obtain ⟨b,d⟩ := mem_powersetCard.mp w
  let e := U.equivOfCardEq (c.trans d.symm)
  let f := fun x : U => (⟨x.val,mem_range.mp (a x.property)⟩ : Fin n)
  let g := fun x : U => (⟨(e x).val,mem_range.mp (b (e x).property)⟩ : Fin n)
  have fi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg Fin.val h)
  have gi : Function.Injective g := fun _ _ h => e.injective (Subtype.ext (congrArg Fin.val h))
  obtain ⟨σ,t⟩ := Equiv.Perm.exists_extending_pair _ _ fi gi
  refine ⟨σ,eq_of_subset_of_card_le (image_subset_iff.mpr ?_)
    (by rw [card_image_of_injective _ (permInj σ),c,d])⟩
  intro x h
  rw [permute,dite_eq_left (mem_range.mp (a h))]
  change (σ (f ⟨x,h⟩)).val ∈ W
  rw [t]
  exact (e _).property

lemma Mold.degreeLe (v : Mold X P r) (k : ℕ)
    (u : U ∈ (range n).powersetCard 2) (w : W ∈ (range n).powersetCard 2) :
    ((v.board k n).atPair U).card ≤ ((v.board k n).atPair W).card := by
  obtain ⟨σ,rfl⟩ := sendPair u w
  apply card_le_card_of_injOn (act σ) _ (actInj σ).injOn
  intro i m
  obtain ⟨p,s,rfl⟩ := mem_image.mp (atPairMem.mp m)
  exact atPairMem.mpr (mem_image.mpr ⟨p,s,by rw [image_image,labelAct]⟩)

lemma Mold.moveV (v : Mold X P r) (k : ℕ) (C : Finset (Copy X n)) (σ : Equiv.Perm (Fin n)) :
    ((v.board k n).v (C.image (act σ))).card = ((v.board k n).v C).card := by
  have e : (v.board k n).v (C.image (act σ)) =
      ((v.board k n).v C).image (permute σ) := by
    ext x
    simp only [Board.v,Mold.board,mem_biUnion,mem_image]
    constructor
    · rintro ⟨_,⟨i,a,rfl⟩,z,b,t⟩
      rw [labelAct] at t
      exact ⟨_,⟨i,a,z,b,rfl⟩,t⟩
    rintro ⟨_,⟨i,a,z,b,rfl⟩,t⟩
    exact ⟨_,⟨i,a,rfl⟩,z,b,by rw [labelAct];exact t⟩
  rw [e,card_image_of_injective _ (permInj σ)]

lemma Mold.moveCrit (v : Mold X P r) (σ : Equiv.Perm (Fin n)) (a : (v.board k n).Crit C) :
    (v.board k n).Crit (C.image (act σ)) := by
  have s := card_image_of_injective C (actInj σ)
  refine ⟨by rw [s];exact a.low,by rw [s];exact a.high,by rw [s,v.moveV];exact a.eq,?_⟩
  intro S h two
  have lt := card_lt_card h
  obtain ⟨A,u,rfl⟩ := subset_image_iff.mp h.1
  rw [s,card_image_of_injective _ (actInj σ)] at lt
  rw [card_image_of_injective _ (actInj σ)] at two ⊢
  rw [v.moveV]
  exact a.proper A ⟨u,fun y => lt.not_ge (card_le_card y)⟩ two

lemma Mold.linksLe (v : Mold X P r) (k q : ℕ) (i z : Copy X n) :
    ((v.board k n).atCrit i q).card ≤ ((v.board k n).atCrit z q).card := by
  obtain ⟨σ,rfl⟩ := sendCopy i z
  apply card_le_card_of_injOn (Finset.image (act σ)) _ (image_injective (actInj σ)).injOn
  intro C m
  obtain ⟨a,t,c⟩ := atCritMem.mp m
  exact atCritMem.mpr ⟨v.moveCrit σ a,mem_image_of_mem _ t,
    (card_image_of_injective _ (actInj σ)).trans c⟩

end
end BES.Greedy
end
