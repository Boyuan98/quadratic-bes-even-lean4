module
public import Transversals
@[expose] public section

/-! The sample space for the pair coins is the disjoint union of
    exactly b fibres, each with N² members. -/
namespace BES.Revision.Sampling
open Finset Construct Seeds
open scoped Classical
noncomputable section
variable {k d β N : ℕ} {F P B : System}

def fibre (p : Finset ℕ) (N : ℕ) : System :=
  univ.image (fun z : p → Fin N => p.image (mark z))

def bank (B : System) (N : ℕ) : System := B.biUnion (fun p => fibre p N)

lemma project {p t : Finset ℕ} (m : t ∈ fibre p N) :
    t.image (fun v => (Nat.unpair v).1) = p := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp m
  rw [image_image]
  simp [Function.comp_def,mark]

lemma bankSize (pair : ∀ p ∈ B, p.card = 2) (N : ℕ) :
    (bank B N).card = B.card * N^2 := by
  have sub : ∀ p ∈ B, (fibre p N).card = N^2 := by
    intro p h
    rw [fibre,card_image_of_injective _ (transInj p N),card_univ]
    simp [pair _ h]
  unfold bank
  rw [card_biUnion, sum_congr rfl sub, sum_const, smul_eq_mul]
  intro p _ q _ ne
  apply disjoint_left.mpr
  intro t u v
  exact ne ((project u).symm.trans (project v))

lemma markedSub (F P : System) (z : (V F) → Fin N) :
    (V (warp (mark z) F)).powersetCard 2 \ warp (mark z) P ⊆
      bank ((V F).powersetCard 2 \ P) N := by
  rw [warpV,warpPowerset (markInj z).injOn,warp,warp,← image_sdiff _ _ (image_injective (markInj z))]
  intro t m
  obtain ⟨p,h,rfl⟩ := mem_image.mp m
  have sp := (mem_powersetCard.mp (mem_sdiff.mp h).1).1
  let y : p → Fin N := fun i => z ⟨i.val,sp i.property⟩
  apply mem_biUnion.mpr
  refine ⟨p,h,mem_image.mpr ⟨y,mem_univ _,?_⟩⟩
  apply image_congr
  intro x hx
  change x ∈ p at hx
  simp [mark,y,hx,sp hx]

theorem exactTransversals (v : Valid k d β F P) (l : 1 ≤ N) :
    ∃ (I U : Finset ℕ) (E L : ℕ → System) (W : System),
    Transversals I U E L N (V F).card ((V F).powersetCard 2 \ P).card ∧
    W.card = ((V F).powersetCard 2 \ P).card * N^2 ∧ (∀ i ∈ I, unpaid E L i ⊆ W) ∧
    (∀ i ∈ I, Valid k d β (E i) (L i)) ∧
    (∀ i ∈ I, (E i).card = F.card) ∧ (∀ i ∈ I, (L i).card = P.card) ∧
    (Adm k F → ∀ i ∈ I, Adm k (E i)) := by
  let T := (V F) → Fin N
  have : Nonempty T := ⟨fun _ => ⟨0,l⟩⟩
  let code := fun z : T => ((Fintype.equivFin T) z).val
  have inj : Function.Injective code :=
    fun _ _ e => (Fintype.equivFin T).injective (Fin.ext e)
  let I := univ.image code
  let f := fun i => mark (Function.invFun code i)
  have j : ∀ i, Function.Injective (f i) := fun _ => markInj _
  let E := fun i => warp (f i) F
  let L := fun i => warp (f i) P
  have eq : ∀ i, verts E i = (V F).image (f i) := fun i => warpV (f i) F
  refine ⟨I,ambient (V F) N,E,L,bank ((V F).powersetCard 2 \ P) N,?_,
    bankSize (fun _ m => (mem_powersetCard.mp (mem_sdiff.mp m).1).2) _,
    fun i _ => markedSub F P (Function.invFun code i),fun i _ => warpValid (j i) v,
    fun i _ => warpCard (j i).injOn,fun i _ => warpCard (j i).injOn,fun a i _ => warpAdm (j i).injOn a⟩
  refine ⟨?_,ambientSize _ _,?_,?_,?_,fun i _ => warpDebt (j i) F P⟩
  · unfold I
    rw [card_image_of_injective _ inj,card_univ]
    simp [T]
  · intro i hi a ha e
    rw [eq,eq] at e
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp ha
    unfold f at e
    rw [Function.leftInverse_invFun inj x,Function.leftInverse_invFun inj y] at e
    exact congrArg code (transInj _ _ e)
  · intro i _
    rw [eq]
    exact markSub _
  intro i _
  rw [eq,card_image_of_injective _ (j i)]

end
end BES.Revision.Sampling
end
