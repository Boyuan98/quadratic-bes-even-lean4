module
public import Profitable
@[expose] public section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

open Filter Topology

lemma halfValid (a : Adm k F) (z : F.Nonempty) :
    Valid k 1 (k/2) F (pairs F (k/2)) := by
  refine ⟨a.1,z,?_,fun S s n l => (a.2 S s n l).1,fun _ _ _ _ _ => one_dvd _,?_⟩
  · intro p m
    obtain ⟨s,t⟩ := mem_powersetCard.mp (mem_filter.mp m).1
    exact ⟨t,s⟩
  intro S s t _ l p m
  obtain ⟨u,c⟩ := mem_powersetCard.mp m
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨u.trans (monoV s),c⟩,
    S.card,l,c,S,s,t,rfl,u⟩

lemma upgraded {α : Type} [DecidableEq α] {M : Finset α} {E L : α → System}
    (hk : 2 ≤ k) (b : Batch k 1 (k/2) M E L) (n : M.Nonempty)
    (a : ∀ i ∈ M, Adm k (E i)) :
    Adm k (M.biUnion E) ∧ Valid k 1 k (M.biUnion E) (M.biUnion (shadowAll E)) := by
  have v := b.validWith hk (.inr rfl) n
  refine ⟨⟨v.triple,fun S s ne l => ?_⟩,v.triple,v.ne,v.pair,v.sparse,v.divides,?_⟩
  · have low := v.sparse S s ne l
    refine ⟨low,fun eq => ?_⟩
    by_contra! high
    obtain ⟨i,m,t⟩ := (b.inside hk (.inr rfl) s ⟨ne,by omega⟩ l).2 (by omega)
    exact high.not_ge (((a i m).2 S t ne l).2 eq)
  exact fun S s t l _ => v.paid S s t l (by omega)

/-- One admissibility-preserving lift suffices. The extra clause also handles
    k=2 and k=3, for which the initial payment threshold is only one. -/
theorem liftHalf (hk : 2 ≤ k) (a : Adm k F) (v : Valid k 1 (k/2) F P)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ G Q : System, Adm k G ∧ Valid k 1 k G Q ∧ ratio F P - ε ≤ ratio G Q := by
  have e : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr v.ne
  let δ := ε/F.card
  have dp : 0 < δ := div_pos ep e
  obtain ⟨M,C,R,h,t,u,c,A⟩ := profitableCopies v dp
  obtain ⟨N,s,l,g⟩ := deletion h
  have x : (M.card:ℝ) ≤ (N.card:ℝ) + (failures k C R M).card := by exact_mod_cast l
  have y := mul_le_mul_of_nonneg_left x dp.le
  have z : ((N.biUnion (unpaid C R)).card:ℝ) ≤ ((M.biUnion (unpaid C R)).card:ℝ) := by
    exact_mod_cast card_le_card (biUnion_subset_biUnion_of_subset_left (unpaid C R) s)
  have ne : N.Nonempty := by
    by_contra! bad
    rw [bad,card_empty,Nat.cast_zero] at y
    linarith [Nat.cast_nonneg (α:=ℝ) (M.biUnion (unpaid C R)).card]
  obtain ⟨adm,w⟩ := upgraded hk g ne (fun i m => A a i (s m))
  obtain ⟨eq,b⟩ := g.cost hk (e:=F.card) (j:=P.card) (fun i m => t i (s m)) (fun i m => u i (s m))
  have d : ((N.biUnion (shadowAll C)).card:ℝ) ≤
      (N.card:ℝ)*P.card + ((N.biUnion (unpaid C R)).card:ℝ) := by exact_mod_cast b
  have loss : ((N.biUnion (unpaid C R)).card:ℝ) ≤ δ*N.card := by linarith
  refine ⟨_,_,adm,w,compareRate (m:=(N.card:ℝ)) ep e ?_ ?_ ?_ ?_ (d.trans (add_le_add_right loss _))⟩
  · exact_mod_cast (show 1 ≤ P.card from paidPosOne v hk (by omega))
  · exact_mod_cast card_pos.mpr ne
  · exact_mod_cast paidPos w hk hk
  exact_mod_cast eq

end
end BES.Construct
end
