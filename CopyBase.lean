module
public import GreedyBoard
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Logic.Equiv.Fintype
@[expose] public section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n r k j q : ℕ} {X p U W : Finset ℕ} {P : System}

abbrev Copy (X : Finset ℕ) (n : ℕ) := (↥X ↪ Fin n)

def label (i : Copy X n) (u : ℕ) :=
  if h : u ∈ X then (i ⟨u,h⟩).val else n+u

lemma labelOn (i : Copy X n) {u : ℕ} (h : u ∈ X) :
    label i u = (i ⟨u,h⟩).val := dite_eq_left h

lemma labelInj (i : Copy X n) : Function.Injective (label i) := by
  intro x y e
  unfold label at e
  split at e <;> split at e
  · exact congrArg Subtype.val (i.injective (Fin.ext e))
  · omega
  · omega
  omega

lemma labelLoc (i : Copy X n) : X.image (label i) ⊆ range n := by
  apply image_subset_iff.mpr
  intro x h
  rw [labelOn i h,mem_range]
  exact Fin.isLt _

lemma copyCard (X : Finset ℕ) (n : ℕ) :
    Fintype.card (Copy X n) = n.descFactorial X.card := by
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]

structure Mold (X : Finset ℕ) (P : System) (r : ℕ) : Prop where
  size : X.card = r+2
  rp : 1 ≤ r
  jp : 1 ≤ P.card
  inside : P ⊆ X.powersetCard 2

def Mold.board (v : Mold X P r) (k n : ℕ) : Board (Copy X n) r k P.card where
  pt i := X.image (label i)
  pay i := warp (label i) P
  ar i := (card_image_of_injective _ (labelInj i)).trans v.size
  charge i := warpCard (labelInj i).injOn
  inside := by
    intro i
    rw [warpPowerset (labelInj i).injOn]
    exact image_subset_image v.inside
  jp := v.jp
  rp := v.rp

lemma Mold.under (v : Mold X P r) (k n : ℕ) (U : Finset ℕ) :
    (choices univ (v.board k n).pt U).card ≤ U.card^(r+2) := by
  let A := choices univ (v.board k n).pt U
  let F : A → (↥X → ↥U) := fun i x =>
    ⟨label i.val x.val,(mem_filter.mp i.property).2 (mem_image_of_mem _ x.property)⟩
  have inj : Function.Injective F := by
    intro i j y
    apply Subtype.ext
    apply Function.Embedding.ext
    intro x
    apply Fin.ext
    have e := congrArg Subtype.val (congrFun y x)
    change label i.val x.val = label j.val x.val at e
    rwa [labelOn _ x.property,labelOn _ x.property] at e
  have z := Fintype.card_le_of_injective _ inj
  rwa [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,v.size] at z

def permute (σ : Equiv.Perm (Fin n)) (u : ℕ) :=
  if h : u < n then (σ ⟨u,h⟩).val else u

lemma permInj (σ : Equiv.Perm (Fin n)) : Function.Injective (permute σ) := by
  intro x y e
  unfold permute at e
  split at e <;> split at e
  · exact congrArg Fin.val (σ.injective (Fin.ext e))
  all_goals omega

def act (σ : Equiv.Perm (Fin n)) (i : Copy X n) : Copy X n :=
  i.trans σ.toEmbedding

lemma actInj (σ : Equiv.Perm (Fin n)) : Function.Injective (act (X:=X) σ) := by
  intro i j e
  exact Function.Embedding.ext (fun x => σ.injective (congrArg (fun z : Copy X n => z x) e))

lemma labelAct (σ : Equiv.Perm (Fin n)) (i : Copy X n) :
    label (act σ i) = permute σ ∘ label i := by
  funext x
  by_cases h : x ∈ X
  · simp [label,permute,h,act]
  simp [label,h,permute]

end
end BES.Greedy
end
