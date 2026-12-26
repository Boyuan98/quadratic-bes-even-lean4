module
public import TenExtra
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

def primary (L D : Fam α) := ∃ R, First L R D
def prim (L : Fam α) := (branches L).filter (primary L)
def ones (L : Fam α) := (branches L).filter (fun D => D.card = 1)
def bunch (Ξ : Finset (Model m L)) (R : Fam α) := Ξ.filter (fun t => t.R = R)
def tax (t : Model m L) := if t.Big then 150 else 0

lemma makeMarket (a : Clean L) (m : ℕ) :
    ∃ Ξ : Finset (Model m L), coherent Ξ ∧ Ξ.card = (prim L).card := by
  suffices ∀ Y ⊆ prim L, ∃ Ξ : Finset (Model m L), coherent Ξ ∧ Ξ.image (fun t => t.D) = Y by
    obtain ⟨Ξ,c,h⟩ := this _ Subset.rfl
    exact ⟨Ξ,c,by rw [← h,card_image_of_injOn c]⟩
  intro Y
  induction Y using Finset.induction_on with
  | empty => exact fun _ => ⟨∅,by simp [coherent],by simp⟩
  | @insert D Y n ih =>
    intro sub
    obtain ⟨Ξ,c,e⟩ := ih ((subset_insert _ _).trans sub)
    obtain ⟨R,y⟩ := (mem_filter.mp (sub (mem_insert_self _ _))).2
    obtain ⟨t,b,_⟩ := modelExists a y m
    have ne : ∀ v ∈ Ξ, v.D ≠ t.D := fun v k z => n (by rw [← e];exact mem_image.mpr ⟨_,k,z.trans b⟩)
    refine ⟨insert t Ξ,?_,by rw [image_insert,e,b]⟩
    intro u x v w eq
    change u.D = v.D at eq
    rcases mem_insert.mp x with rfl|i <;> rcases mem_insert.mp w with rfl|j
    · rfl
    · exact (ne _ j eq.symm).elim
    · exact (ne _ i eq).elim
    exact c i j eq

lemma groupTax (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (c : coherent Ξ) (f : Guard L C E) (x : R ∈ ones L) :
    (∑ t ∈ bunch Ξ R, tax t) ≤ 150 + ∑ p ∈ extraPairs Ξ R, bank Ξ C E p := by
  have r : Root L R := ⟨branchMem.mp (mem_filter.mp x).1,(mem_filter.mp x).2⟩
  have d : (bunch Ξ R).card ≤ 3 := by
    apply le_trans _ (bounds a r).1
    apply card_le_card_of_injOn (fun t : Model m L => t.D)
    · intro t m
      have e := (mem_filter.mp m).2
      exact mem_filter.mpr ⟨branchMem.mpr t.first.2.1.1,e ▸ t.first⟩
    exact fun _ u _ v y => c (mem_filter.mp u).1 (mem_filter.mp v).1 y
  have z := sum_le_sum (s:=bunch Ξ R) (fun t _ => show tax t ≤ 150 by unfold tax;split <;> omega)
  rw [sum_const,smul_eq_mul] at z
  by_cases b : (bunch Ξ R).card ≤ 1
  · omega
  by_cases y : ∃ t ∈ bunch Ξ R, t.Big
  · obtain ⟨t,k,u⟩ := y
    obtain ⟨v,w,n⟩ := alt (show 2 ≤ (bunch Ξ R).card by omega) t
    obtain ⟨o,e⟩ := mem_filter.mp k
    obtain ⟨i,j⟩ := mem_filter.mp w
    have g : t.Cross v.D := ⟨by rw [e,← j];exact v.first,fun m => n (c o i m.symm),u⟩
    have s := extrasPaid a h hm f o g
    rw [e] at s
    omega
  rw [sum_eq_zero (fun t m => show tax t = 0 from ite_eq_right (fun k => y ⟨t,m,k⟩))]
  omega

lemma totalTax (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (c : coherent Ξ) (f : Guard L C E) :
    ∑ t ∈ Ξ, tax t ≤ 150*(ones L).card + ∑ R ∈ ones L, ∑ p ∈ extraPairs Ξ R, bank Ξ C E p := by
  have z := sum_le_sum (s:=ones L) (fun _ x => groupTax a h hm c f x)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm] at z
  have d : (ones L : Set (Fam α)).PairwiseDisjoint (bunch Ξ) := by
    intro R _ S _ n
    exact disjoint_left.mpr fun _ i j => n ((mem_filter.mp i).2.symm.trans (mem_filter.mp j).2)
  have sub : Ξ ⊆ (ones L).biUnion (bunch Ξ) := by
    intro t x
    exact mem_biUnion.mpr ⟨t.R,mem_filter.mpr ⟨branchMem.mpr t.first.1.1,t.first.1.2⟩,mem_filter.mpr ⟨x,rfl⟩⟩
  rw [← sum_biUnion d] at z
  exact (sum_le_sum_of_subset sub).trans z

lemma payAll (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (c : coherent Ξ) (f : Guard L C E) :
    (∑ t ∈ Ξ, coins Ξ C E t) + (∑ t ∈ Ξ, tax t) ≤ 150*(ones L).card +
      (∑ p ∈ allP L, low Ξ C E p)*factor m + ∑ p ∈ allP L, bank Ξ C E p := by
  have ls : ∀ t ∈ Ξ, t.small ⊆ allP L :=
    fun t _ _ v => allMono (firstBox a t.first).1.sub (lock v)
  have l := Nat.mul_le_mul_right (factor m) (collect (disSmall a c) ls (low Ξ C E))
  have pw : (ones L : Set (Fam α)).PairwiseDisjoint (extraPairs Ξ) :=
    fun _ i _ j n => extraPW a h hm (mem_filter.mp i).1 (mem_filter.mp j).1 n
  have d : Disjoint (Ξ.biUnion high) ((ones L).biUnion (extraPairs Ξ)) := by
    apply disjoint_left.mpr
    intro p i j
    obtain ⟨v,_,y⟩ := mem_biUnion.mp i
    obtain ⟨R,_,z⟩ := mem_biUnion.mp j
    obtain ⟨_,t,_,_,B,k,x⟩ := mem_filter.mp z
    exact k.off a h hm x v y
  have s : Ξ.biUnion high ∪ (ones L).biUnion (extraPairs Ξ) ⊆ allP L := by
    refine union_subset (biUnion_subset.mpr ?_) (biUnion_subset.mpr fun _ _ => filter_subset _ _)
    intro t _ p y
    obtain ⟨U,k,rfl⟩ := highMem.mp y
    obtain ⟨b,u⟩ := k.1.box a h
    exact allMono b.sub u
  have z := sum_le_sum_of_subset (f:=bank Ξ C E) s
  rw [sum_union d,sum_biUnion (disHigh a h hm c),sum_biUnion pw] at z
  have y := totalTax a h hm c f
  unfold coins pot
  rw [sum_add_distrib,← sum_mul]
  omega

theorem payPrim (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (c : coherent Ξ) (f : Guard L C E) (e : Ξ.card = (prim L).card) :
    (prim L).card * (150*factor m) ≤ 300*(prim L).card + 150*(ones L).card +
      (∑ p ∈ allP L, low Ξ C E p)*factor m + ∑ p ∈ allP L, bank Ξ C E p := by
  have z := sum_le_sum (s:=Ξ) fun _ x => perBranch a h hm c x f
  change _ ≤ ∑ t ∈ Ξ, (coins Ξ C E t + 300 + tax t) at z
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,e] at z
  have := payAll a h hm c f
  omega

end Model
end
end BES.Ten
end
