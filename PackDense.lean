module
public import CopySupply
public import CopyUnion
public import RepeatValid
@[expose] public section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

open Greedy Filter Topology

/-- The packing produces *admissible* systems for all sufficiently large orders. -/
def Dense (k : ℕ) (t : ℝ) := ∀ b < t, ∀ᶠ n in atTop, b < admDensity k n

lemma embedCard {H : System} (l : 1 ≤ n) (a : Adm k H) (v : V H ⊆ range n) :
    H.card ≤ extremum n (Adm k) := by
  let f : ℕ → Fin n := fun x => if h : x < n then ⟨x,h⟩ else ⟨0,l⟩
  have h : Set.InjOn f (V H) := by
    intro x h y t e
    simpa [f,mem_range.mp (v h),mem_range.mp (v t)] using congrArg Fin.val e
  have s : warp f H ⊆ (univ : Finset (Fin n)).powerset :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  have m : warp f H ∈ systems n (Adm k) :=
    mem_filter.mpr ⟨mem_powerset.mpr s,warpAdm h a⟩
  rw [← warpCard h]
  exact Finset.le_sup m

lemma mergeCopies (hk : 2 ≤ k) (a : Adm k F) (v : Valid k 1 k F P)
    (m : Mold (V F) P r) (l : 1 ≤ n) {M : Finset (Copy (V F) n)}
    (u : (m.board k n).Indep M) (w : (m.board k n).Wide M) :
    M.card*F.card ≤ extremum n (Adm k) := by
  let H := m.board k n
  let E : Copy (V F) n → System := fun i => warp (label i) F
  have p : verts E = H.pt := funext (fun _ => warpV _ _)
  have q : ∀ i ∈ M, Valid k 1 k (E i) (H.pay i) := fun i _ => warpValid (labelInj i) v
  have adm := u.merge w p q hk (fun i _ => warpAdm (labelInj i).injOn a)
  have s : V (M.biUnion E) ⊆ range n := by
    intro x hx
    obtain ⟨e,g,t⟩ := mem_biUnion.mp hx
    obtain ⟨i,_,z⟩ := mem_biUnion.mp g
    have y : x ∈ verts E i := Block.edgeV z t
    rw [p] at y
    exact labelLoc i y
  have c : ∀ i ∈ M, (E i).card = F.card := fun i _ => warpCard (labelInj i).injOn
  have e := embedCard l adm s
  rwa [card_biUnion ((w.pile p q).sep hk),sum_congr rfl c,sum_const,smul_eq_mul] at e

theorem packCovered (hk : 2 ≤ k) (a : Adm k F) (v : Valid k 1 k F P) :
    Dense k (ratio F P/2) := by
  obtain ⟨e,t⟩ := v.ne
  have z : 3 ≤ (V F).card := (v.triple _ t).ge.trans (card_le_card (Block.edgeV t))
  let r := (V F).card - 2
  have m : Mold (V F) P r := by
    refine ⟨by unfold r;omega,by unfold r;omega,paidPos v hk hk,?_⟩
    exact fun p h => mem_powersetCard.mpr ⟨(v.pair p h).2,(v.pair p h).1⟩
  have ep : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr v.ne
  have jp : 0 < (P.card:ℝ) := by exact_mod_cast paidPos v hk hk
  intro b l
  have pos : max 0 (b/F.card) < target P.card := by
    rw [max_lt_iff,target,div_lt_iff₀ ep]
    constructor
    · positivity
    unfold ratio at l
    convert l using 1
    ring
  obtain ⟨c,u,y⟩ := exists_between pos
  have cp := lt_of_le_of_lt (le_max_left _ _) u
  have x := (div_lt_iff₀ ep).mp (lt_of_le_of_lt (le_max_right _ _) u)
  filter_upwards [eventually_ge_atTop 1,m.pack hk cp y] with n hn h
  obtain ⟨M,i,w,g⟩ := h
  have d : (M.card:ℝ)*F.card ≤ (extremum n (Adm k):ℝ) := by
    exact_mod_cast mergeCopies hk a v m hn i w
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [admDensity,lt_div_iff₀ (pow_pos np 2)]
  exact (mul_lt_mul_of_pos_right x (pow_pos np 2)).trans
    (by rw [mul_right_comm];exact (mul_lt_mul_of_pos_right g ep).trans_le d)

#print axioms packCovered

end
end BES.Construct
end
