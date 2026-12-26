module
public import CopyAction
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
@[expose] public section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n r k j q : ℕ} {X p U W : Finset ℕ} {P : System}
variable {i z : Copy X n} {C S : Finset (Copy X n)}

lemma Mold.degree (v : Mold X P r) {g : ℕ} (large : 2 ≤ n)
    (t : ∀ p ∈ (range n).powersetCard 2, ((v.board k n).atPair p).card = g) :
    g ≤ 2*P.card*n^r := by
  let H := v.board k n
  let A := (range n).powersetCard 2
  have fit : ∀ i, H.pay i ⊆ A := by
    intro i p m
    obtain ⟨s,c⟩ := mem_powersetCard.mp (H.inside i m)
    exact mem_powersetCard.mpr ⟨s.trans (labelLoc i),c⟩
  have eq : (univ : Finset (Copy X n)).card * P.card = A.card * g := by
    apply card_mul_eq_card_mul (fun i p => p ∈ H.pay i) _ t
    intro i _
    have y : A.bipartiteAbove (fun i p => p ∈ H.pay i) i = H.pay i := by
      ext p
      rw [mem_bipartiteAbove]
      exact ⟨And.right,fun m => ⟨fit i m,m⟩⟩
    rw [y,H.charge]
  unfold A at eq
  rw [card_powersetCard,card_range,card_univ,copyCard,v.size,
    ← Nat.descFactorial_mul_descFactorial (show 2 ≤ r+2 by omega),
    Nat.add_sub_cancel_right,Nat.descFactorial_eq_factorial_mul_choose n 2,
    show Nat.factorial 2 = 2 by decide] at eq
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos large)
  rw [mul_comm g,← eq]
  have u := (Nat.descFactorial_le_pow (n-2) r).trans
    (Nat.pow_le_pow_left (Nat.sub_le n 2) r)
  apply (Nat.mul_le_mul_right P.card (Nat.mul_le_mul_right (2*n.choose 2) u)).trans
  exact le_of_eq (by ring)

theorem Mold.regular (v : Mold X P r) (hk : 2 ≤ k) (large : r*k+2 ≤ n) :
    ∃ g h, (v.board k n).Regular n g h := by
  have z : 2 ≤ n := by omega
  have e := Nat.mul_le_mul_left r (show 1 ≤ k by omega)
  have l : X.card ≤ n := by rw [v.size];omega
  have ne : Nonempty (Copy X n) := Fintype.card_pos_iff.mp
    (by rw [copyCard];exact Nat.descFactorial_pos.mpr l)
  obtain ⟨i⟩ := ne
  obtain ⟨p,a,b⟩ := exists_subset_card_eq (show 2 ≤ (range n).card by rwa [card_range])
  have m := mem_powersetCard.mpr ⟨a,b⟩
  let H := v.board k n
  have t : ∀ x ∈ (range n).powersetCard 2, (H.atPair x).card = (H.atPair p).card :=
    fun _ y => (v.degreeLe k y m).antisymm (v.degreeLe k m y)
  refine ⟨_,fun q => (H.atCrit i q).card,large,hk,labelLoc,v.under k n,t,v.degree z t,?_,⟨i⟩⟩
  exact fun x q => (v.linksLe k q x i).antisymm (v.linksLe k q i x)

end
end BES.Greedy
end
