module
public import ThinCount
public import RepeatParts
public import Mathlib.Data.Nat.Pairing
@[expose] public section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

def mark {X : Finset ℕ} (z : X → Fin N) (x : ℕ) :=
  Nat.pair x (if h : x ∈ X then (z ⟨x,h⟩).val else 0)

lemma markInj {X : Finset ℕ} (z : X → Fin N) : Function.Injective (mark z) :=
  fun _ _ e => (Nat.pair_eq_pair.mp e).1

lemma transInj (X : Finset ℕ) (N : ℕ) :
    Function.Injective (fun z : X → Fin N => X.image (mark z)) := by
  intro z y eq
  funext a
  have h : mark z a.val ∈ X.image (mark y) := eq.le (mem_image_of_mem (mark z) a.property)
  obtain ⟨w,_,e⟩ := mem_image.mp h
  obtain ⟨t,u⟩ := Nat.pair_eq_pair.mp e
  subst w
  exact Fin.ext (by simpa [a.property] using u.symm)

def ambient (X : Finset ℕ) (N : ℕ) :=
  (X ×ˢ range N).image (fun v => Nat.pair v.1 v.2)

lemma ambientSize (X : Finset ℕ) (N : ℕ) : (ambient X N).card = X.card*N := by
  have inj : Function.Injective (fun v : ℕ × ℕ => Nat.pair v.1 v.2) :=
    fun _ _ h => Prod.ext (Nat.pair_eq_pair.mp h).1 (Nat.pair_eq_pair.mp h).2
  rw [ambient,card_image_of_injective _ inj,card_product,card_range]

lemma markSub {X : Finset ℕ} (z : X → Fin N) : X.image (mark z) ⊆ ambient X N := by
  apply image_subset_iff.mpr
  intro x h
  exact mem_image.mpr ⟨(x,(z ⟨x,h⟩).val),mem_product.mpr ⟨h,mem_range.mpr (Fin.isLt _)⟩,
    by simp [mark,h]⟩

structure Transversals (I U : Finset ℕ) (E L : ℕ → System) (N s b : ℕ) : Prop where
  size : I.card = N^s
  room : U.card = s*N
  inj : Set.InjOn (verts E) I
  sub : ∀ i ∈ I, verts E i ⊆ U
  order : ∀ i ∈ I, (verts E i).card = s
  debts : ∀ i ∈ I, (unpaid E L i).card = b

theorem transversals (v : Valid k d β F P) (l : 1 ≤ N) :
    ∃ (I U : Finset ℕ) (E L : ℕ → System),
    Transversals I U E L N (V F).card ((V F).powersetCard 2 \ P).card ∧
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
  refine ⟨I,ambient (V F) N,E,L,?_,fun i _ => warpValid (j i) v,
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
end BES.Construct
end
