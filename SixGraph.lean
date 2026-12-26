module
public import SixForest
@[expose] public section
namespace BES.Six
open Finset Block Chains Reserve TypeA TypeB Incidence Growth GlobalCount Charge LinkCount
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}
variable {C I L : Finset (Fam α)} {M P U Z H E : Fam α}

def edge (I : Finset (Fam α)) (m : Fam α → Fam α) : Vertex α → Vertex α → Prop
  | .inl K, .inr p => K ∈ I ∧ p ∈ m K
  | .inr p, .inl K => K ∈ I ∧ p ∈ m K
  | _, _ => False

def incidence (I : Finset (Fam α)) (m : Fam α → Fam α) : SimpleGraph (Vertex α) where
  Adj := edge I m
  symm := by constructor; intro x y h;cases x <;> cases y <;> exact h
  loopless := by constructor;intro x;cases x <;> exact id

theorem acyclicFour (a : Adm k G) (hk : 12 ≤ k) (six : 6 ∣ k)
    {f g m : Fam α → Fam α} (tiles : ∀ K ∈ I, Tile G K (f K) (g K) (m K)) :
    (incidence I m).IsAcyclic := by
  classical
  intro x w cy
  let L := I.filter fun K => Sum.inl K ∈ w.support
  let P := (I.biUnion m).filter fun p => Sum.inr p ∈ w.support
  have side : ∀ K, Sum.inl K ∈ w.support →
      ∃ p q, p ≠ q ∧ p ∈ P ∧ q ∈ P ∧ p ∈ m K ∧ q ∈ m K := by
    intro K i
    obtain ⟨y,z,d,u,v,r,s⟩ := neighbours cy i
    cases y with
    | inl => exact False.elim r
    | inr p =>
      cases z with
      | inl => exact False.elim s
      | inr q =>
        change K ∈ I ∧ p ∈ m K at r
        change K ∈ I ∧ q ∈ m K at s
        exact ⟨p,q,fun e => d (congrArg Sum.inr e),
          mem_filter.mpr ⟨mem_biUnion.mpr ⟨K,r.1,r.2⟩,u⟩,
          mem_filter.mpr ⟨mem_biUnion.mpr ⟨K,s.1,s.2⟩,v⟩,r.2,s.2⟩
  have right : ∀ p, Sum.inr p ∈ w.support →
      p ∈ P ∧ 2 ≤ deg (flip (fun K p => p ∈ m K)) L p := by
    intro p i
    obtain ⟨y,z,d,u,v,r,s⟩ := neighbours cy i
    cases y with
    | inr => exact False.elim r
    | inl K =>
      cases z with
      | inr => exact False.elim s
      | inl J =>
        change K ∈ I ∧ p ∈ m K at r
        change J ∈ I ∧ p ∈ m J at s
        refine ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨K,r.1,r.2⟩,i⟩,?_⟩
        unfold deg
        exact one_lt_card.mpr ⟨K,mem_filter.mpr ⟨mem_filter.mpr ⟨r.1,u⟩,r.2⟩,
          J,mem_filter.mpr ⟨mem_filter.mpr ⟨s.1,v⟩,s.2⟩,fun e => d (congrArg Sum.inl e)⟩
  apply forest a hk six (I:=L) (P:=P) (m:=m) (g:=g) (f:=f) (fun K i => tiles K (mem_filter.mp i).1)
  · have h := w.start_mem_support
    cases x with
    | inl K =>
      obtain ⟨p,_,_,v,_⟩ := side K h
      exact ⟨p,v⟩
    | inr p => exact ⟨p,(right p h).1⟩
  · intro K i
    obtain ⟨p,q,n,u,v,y,z⟩ := side K (mem_filter.mp i).2
    unfold deg
    refine one_lt_card.mpr ⟨p,?_,q,?_,n⟩
    · rw [@Finset.mem_filter _ (fun p => p ∈ m K) (fun a => Classical.propDecidable (a ∈ m K))];exact ⟨u,y⟩
    rw [@Finset.mem_filter _ (fun p => p ∈ m K) (fun a => Classical.propDecidable (a ∈ m K))];exact ⟨v,z⟩
  exact fun p i => (right p (mem_filter.mp i).2).2
#print axioms acyclicFour

end BES.Six
end
