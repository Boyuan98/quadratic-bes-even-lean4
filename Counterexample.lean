module
public import PaperPairs
@[expose] public section
namespace BES.Obstruction
open Finset Seeds
section
variable {G : System} {k : ℕ}

/-- A finite enumerator for exactly the paid pairs. -/
def scan (G : System) (m : ℕ) :=
  (G.powerset.filter (fun S => 0 < S.card ∧ (V S).card = S.card+2 ∧ S.card ≤ m)).biUnion
    (fun S => (V S).powersetCard 2)

lemma scan_eq (G : System) (m : ℕ) : scan G m = pairs G m := by
  ext p
  rw [scan,mem_biUnion,LinkCount.memPairs]
  constructor
  · rintro ⟨S,w,t⟩
    obtain ⟨s,n,e,l⟩ := mem_filter.mp w
    obtain ⟨u,c⟩ := mem_powersetCard.mp t
    exact ⟨_,l,c,S,mem_powerset.mp s,⟨card_pos.mp n,e⟩,rfl,u⟩
  rintro ⟨j,l,c,S,s,t,rfl,u⟩
  exact ⟨S,mem_filter.mpr ⟨mem_powerset.mpr s,card_pos.mpr t.1,t.2,l⟩,mem_powersetCard.mpr ⟨u,c⟩⟩

def check (k : ℕ) (G : System) : Bool :=
  decide (∀ e ∈ G, e.card = 3) &&
  decide (∀ S ∈ G.powerset, 0 < S.card → S.card ≤ k →
    S.card + 2 ≤ (V S).card ∧ (S.card = k → S.card + 3 ≤ (V S).card))

lemma sound (h : check k G = true) : Adm k G := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,fun S s n => h.2 S (mem_powerset.mpr s) (card_pos.mpr n)⟩

/-- Two copies of abc,bxy,cxy,auv,xuv. The second (a,b) is the first (b,u). -/
def left : System := {{0,1,2},{1,3,4},{2,3,4},{0,5,6},{3,5,6}}
def right : System := {{1,5,7},{5,8,9},{7,8,9},{1,10,11},{8,10,11}}
def eight : System := left ∪ {{1,5,7},{5,8,9},{7,8,9}}
def common : Finset ℕ := {1,5}

set_option maxHeartbeats 12000000 in
lemma facts : check 8 left = true ∧ check 8 right = true ∧
    V left ∩ V right = common ∧ common.card = 2 ∧
    left ∩ right = ∅ ∧ left.card = 5 ∧ right.card = 5 ∧
    common ∉ scan left 4 ∧ common ∈ scan right 1 ∧ common ∈ scan left 5 ∧
    eight ⊆ left ∪ right ∧ eight.card = 8 ∧ (V eight).card = 10 := by decide +kernel

/-- Two admissible copies can meet in just two vertices with pairwise
    disjoint half-payments and still violate the original k-edge condition. -/
theorem naiveFails :
    Adm 8 left ∧ Adm 8 right ∧ left.card = 5 ∧ right.card = 5 ∧ Disjoint left right ∧
    (V left ∩ V right).card = 2 ∧ Disjoint (pairs left 4) (pairs right 4) ∧
    common ∈ pairs left 5 ∧ common ∈ pairs right 1 ∧
    eight ⊆ left ∪ right ∧ eight.card = 8 ∧ (V eight).card = 10 ∧
    ¬ Avoid 8 (left ∪ right) := by
  obtain ⟨a,b,q,c,h,i,j,u,v,w,s,e,l⟩ := facts
  rw [scan_eq] at u v w
  refine ⟨sound a,sound b,i,j,disjoint_iff_inter_eq_empty.mpr h,q ▸ c,?_,w,v,s,e,l,?_⟩
  · apply disjoint_left.mpr
    intro p x y
    have z : p ⊆ V left ∩ V right :=
      subset_inter ((Block.edgeV x).trans (pairSupport left 4))
        ((Block.edgeV y).trans (pairSupport right 4))
    rw [q] at z
    obtain ⟨_,_,o,_⟩ := LinkCount.memPairs.mp x
    exact u ((eq_of_subset_of_card_le z (by omega)) ▸ x)
  intro avoid
  have := avoid.2 eight s e
  omega

#print axioms naiveFails

end
end BES.Obstruction
end
