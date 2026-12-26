module
public import TenGroup
@[expose] public section
namespace BES.Ten
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}
open BES.Tree
variable {U W₀ P₀ I₀ J₀ : Shape} {x y z : Node}
namespace Model
variable {t v : Model m L}
variable {Ξ : Finset (Model m L)}

def fixed (Ξ : Finset (Model m L)) (C E : Finset (Fam α)) (p : Finset α) :=
  if p ∈ near L then 150*factor m - bank Ξ C E p else 0
def area (L D : Fam α) := shadow D ∪ raw L D

lemma fac (hm : 2 ≤ m) : 2 ≤ factor m := by
  have x := (Rec.bounds (3*m) (by omega)).1
  have := Nat.factorial_pos (3*m)
  unfold factor;omega
lemma priceEq (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) (p : Finset α) :
    fixed Ξ C E p + low Ξ C E p * factor m + bank Ξ C E p = cap m L C E p * factor m := by
  by_cases n : p ∈ near L
  · have := fac hm
    simp only [fixed,n,ite_true,bank,low,not_true_eq_false,and_false,ite_false,cap]
    split <;> omega
  rw [fixed,ite_eq_right n,bank,ite_eq_right n,zero_add,← add_mul,
    Nat.add_sub_of_le (lowBound a h)]

lemma areaPW (a : Clean L) : (branches L : Set (Fam α)).PairwiseDisjoint (area L) := by
  intro D x B y n
  have s := branchMem.mp x
  have b := branchMem.mp y
  apply disjoint_union_left.mpr
  exact ⟨disjoint_union_right.mpr ⟨disjoint_left.mpr fun _ i j => n (unique s b i j),
    disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 (shadowMono s.sub i)⟩,
    disjoint_union_right.mpr ⟨disjoint_left.mpr fun _ i j => (mem_sdiff.mp i).2 (shadowMono b.sub j),
    disRaw a x y n⟩⟩

lemma rawThree (a : Clean L) (b : Component L D) (c : D.card = 3) (r : p ∈ raw L D) :
    ¬ Can L p := by
  rintro ⟨B,t,g⟩
  have d := diaBox a t
  have ne : D ≠ B := by intro e;rw [e,t.2] at c;contradiction
  have o : p ∈ raw L B := mem_sdiff.mpr ⟨nr.mpr (.inr
    ((show Box B B 2 from ⟨Subset.rfl,d.t,d.c⟩).wit (mem_sdiff.mp g).1)),(mem_sdiff.mp r).2⟩
  exact disjoint_left.mp (disRaw a (branchMem.mpr b) (branchMem.mpr t.1) ne) r o

lemma rawOrFirst (a : Clean L) (d : Component L D) (c : D.card = 2) :
    primary L D ∨ (raw L D).Nonempty := by
  obtain ⟨_,_,_,x,y⟩ := compBound a d
  obtain ⟨p,m,o⟩ := exists_mem_notMem_of_card_lt_card (show (shadow D).card < (near D).card by omega)
  by_cases z : p ∈ shadow L
  · obtain ⟨pc,e,u,v⟩ := sh.mp z
    obtain ⟨R,b,h⟩ := componentExists a.a u
    have q := sh.mpr (show p.card = 2 ∧ ∃ e ∈ R, p ⊆ e from ⟨pc,e,h,v⟩)
    have ne : R ≠ D := by rintro rfl;exact o q
    have s := diaBox a (show Dia L D from ⟨d,c⟩)
    have k : R.card = 1 := by
      have l := (compBound a b).1
      by_contra bad
      obtain ⟨J,i,t,w,r⟩ := choosePart a.a b (by decide) (shNear (tripleSub a.a b.sub) q)
        (r:=2) (by decide) (by omega) (.inl le_rfl)
      have f := (Box.add a.a (show Box L J 2 from ⟨i.trans b.sub,t,r⟩) s
        (Disjoint.mono_left i (apart a.a b d ne)) (by decide) (mem_powersetCard.mpr ⟨w,pc⟩)
        (mem_powersetCard.mpr (nv m))).1
      exact (a.ban _ f.sub f.t).1 f.c
    exact .inl ⟨R,⟨b,k⟩,⟨d,c⟩,p,mem_sdiff.mpr ⟨mem_powersetCard.mpr (nv m),o⟩,q⟩
  exact .inr ⟨p,mem_sdiff.mpr ⟨m,z⟩⟩

lemma componentPrice (a : Clean L) (hm : 2 ≤ m) (d : Component L D) :
    (450*factor m-150)*D.card + (if D.card=1 then 150 else 0) +
      (if primary L D then 300 else 0) ≤
    (∑ p ∈ area L D, fixed Ξ C E p) + (if primary L D then 150*factor m else 0) := by
  obtain ⟨lo,hi,_,shc,nc⟩ := compBound a d
  have shw : ∀ p ∈ shadow D, fixed Ξ C E p = 150*factor m := by
    intro p u
    have z := shadowMono d.sub u
    simp [fixed,bank,shNear a.a.1 z,z]
  have sep : Disjoint (shadow D) (raw L D) := disjoint_left.mpr fun _ u v => (mem_sdiff.mp v).2 (shadowMono d.sub u)
  rw [area,sum_union sep,sum_congr rfl shw,sum_const,smul_eq_mul,shc]
  have := fac hm
  by_cases b : D.card = 1
  · rw [b];split_ifs <;> omega
  by_cases c : D.card = 2
  · rw [c,ite_eq_right (by decide : ¬ (2:ℕ)=1)]
    rcases rawOrFirst a d c with u|⟨p,x⟩
    · simp only [u,ite_true];omega
    have k := single_le_sum (f:=fixed Ξ C E) (fun _ _ => Nat.zero_le _) x
    have n := nearMono d.sub (mem_sdiff.mp x).1
    rw [fixed,ite_eq_left n,bank,ite_eq_left n] at k
    split at k <;> split_ifs <;> omega
  have e : D.card = 3 := by omega
  have inc : near D ⊆ shadow L ∩ near D ∪ raw L D := by
    intro p y
    by_cases x : p ∈ shadow L
    · exact mem_union_left _ (mem_inter.mpr ⟨x,y⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨y,x⟩)
  have u := (card_le_card inc).trans (card_union_le _ _)
  have := card_le_card (missing a d e)
  have l : 2 ≤ (raw L D).card := by omega
  have w : ∀ p ∈ raw L D, fixed Ξ C E p = 150*factor m := by
    intro p y
    simp [fixed,bank,nearMono d.sub (mem_sdiff.mp y).1,rawThree a d e y]
  rw [sum_congr rfl w,sum_const,smul_eq_mul,e]
  have := Nat.mul_le_mul_right (150*factor m) l
  split_ifs <;> omega

end Model
end
end BES.Ten
end
