module
public import TreeTouch
@[expose] public section
namespace BES.Tree
open Finset
open scoped Classical
noncomputable section
variable {I J K B S T H : Shape} {p q r : Node} {i j l n m : ℕ}

lemma mpos (j : ℕ) : j ≤ 2*j*j+1 := by cases j <;> nlinarith
lemma Mstep (j : ℕ) : M (j+1) + 1 = M j + (4*j+2) := by
  unfold M
  have e : j ≤ 2*j*j+1 := mpos _
  have e' : j+1 ≤ 2*(j+1)*(j+1)+1 := by nlinarith
  zify [e,e']
  ring

lemma touchOne (g : Good I) (s : p ∈ leaves I) :
    ((legal I).filter (fun q => ¬ Disjoint (born p) q)).card = 4*I.card-2 := by
  have y := zeroCount g (singleton_subset_iff.mpr s)
  have eq : bucket I {p} 0 = (legal I).filter (fun q => Disjoint (born p) q) := by
    ext q
    by_cases d : Disjoint (born p) q <;> simp [bucket,hits,d]
  rw [eq,card_singleton] at y
  have e := card_filter_add_card_filter_not (s:=legal I) (fun q => Disjoint (born p) q)
  rw [g.num] at e
  have pos := card_pos.mpr (show I.Nonempty from ⟨p,(mem_filter.mp s).1⟩)
  have k := Mstep (I.card-1)
  rw [Nat.sub_add_cancel pos] at k
  change ((legal I).filter (fun q => Disjoint (born p) q)).card + ((legal I).filter (fun q => ¬ Disjoint (born p) q)).card = M I.card at e
  omega

lemma touchSum (g : Good I) (s : T ⊆ leaves I) :
    (∑ q ∈ legal I, (hits T q).card) = T.card * (4*I.card-2) := by
  have h : ∀ q, (hits T q).card = ∑ p ∈ T, if ¬ Disjoint (born p) q then 1 else 0 := by
    intro q;rw [← sum_filter,sum_const,smul_eq_mul,mul_one];rfl
  simp only [h]
  rw [sum_comm]
  suffices ∀ p ∈ T, (∑ q ∈ legal I, if ¬ Disjoint (born p) q then 1 else 0 : ℕ) = 4*I.card-2 by
    rw [sum_congr rfl this,sum_const,smul_eq_mul]
  intro p m
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,touchOne g (s m)]

lemma classify (I T : Shape) (w : ℕ → ℕ) :
    (∑ q ∈ legal I, w (hits T q).card) =
      (bucket I T 0).card*w 0 + (bucket I T 1).card*w 1 + (bucket I T 2).card*w 2 := by
  unfold bucket
  simp only [← smul_eq_mul,← sum_const,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro q h
  have l := hitLe q T
  rw [(legalInfo h).2.1] at l
  rcases (show (hits T q).card = 0 ∨ (hits T q).card = 1 ∨ (hits T q).card = 2 by omega)
    with e|e|e <;> simp [e]

lemma numeric (j l a b c : ℕ) (h : l ≤ j)
    (t : a+b+c = M j) (s : b+c*2 = l*(4*j-2)) (z : a+l = M (j-l)) :
    a = n0 j l ∧ b = n1 j l ∧ c = n2 l := by
  by_cases e : l = 0
  · subst l;simp [n0,n1,n2] at *;omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left] at z
  unfold n0 n1 n2
  have u : 2*l*(2*(l+d)+1-2*l) = 2*l*(2*d+1) := by congr 1;omega
  have v : 2*l*(l-1) + 2*l = 2*l*l := by rw [← Nat.mul_succ];congr 1;omega
  have w : l*(4*(l+d)-2) + l*2 = l*(4*(l+d)) := by rw [← mul_add,Nat.sub_add_cancel (by omega)]
  have y : M (l+d) + (l+d) = 2*(l+d)*(l+d)+1 := Nat.sub_add_cancel (mpos _)
  have x : M d + d = 2*d*d+1 := Nat.sub_add_cancel (mpos _)
  rw [u]
  have k : b = 2*l*(2*d+1) := by linarith
  have r : c = 2*l*(l-1) := by linarith
  omega

theorem degrees (g : Good I) (s : T ⊆ leaves I) :
    (bucket I T 0).card = n0 I.card T.card ∧
    (bucket I T 1).card = n1 I.card T.card ∧
    (bucket I T 2).card = n2 T.card := by
  apply numeric _ _ _ _ _ (card_le_card (s.trans (filter_subset _ _))) _ _ (zeroCount g s)
  · simpa [g.num] using (classify I T (fun _ => 1)).symm
  simpa [touchSum g s] using (classify I T id).symm

end
end BES.Tree
end
