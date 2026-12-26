module
public import TenShort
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

def Big (t : Model m L) := runs t.ok 4
lemma Big.num (b : t.Big) : (Tree.pack t.ok 2).card = 3 :=
  (smallRows t.seedOK b (by decide)).2.1
lemma runsAll (w : runs t.ok (3*m+1)) (l : i ≤ 3*m) : runs t.ok i :=
  w.down (by omega)
lemma fullPay (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) (c : coherent Ξ)
    (x : t ∈ Ξ) (f : Guard L C E) (w : runs t.ok (3*m+1)) :
    150*factor m ≤ coins Ξ C E t + 450 := by
  let n := 3*m
  have l : 4 ≤ n := by unfold n;omega
  have g : ∀ I ∈ fail t.ok n, 3 ≤ I.card := by
    intro I u
    obtain ⟨⟨b,v⟩,o,z⟩ := failMem.mp u
    have := b.pos
    by_contra! k
    by_cases e : I.card = 1
    · rw [oneKey b e] at z
      exact z t.seedOK
    have m' : I ∈ miss t.ok 2 := mem_filter.mpr ⟨qry.mpr ⟨⟨b,by omega⟩,o⟩,z⟩
    exact w 2 le_rfl (by omega) (card_pos.mpr (show (miss t.ok 2).Nonempty from ⟨_,m'⟩))
  have u : 4 ≤ (Tree.pack t.ok 3).card := by
    have y := largeRows t.seedOK (w.down (show 3+1 ≤ 3*m+1 by omega)) le_rfl
    omega
  let A := ((BES.Tree.forest n).filter (Tree.OK t.ok)).erase {Tree.seed}
  have ok : ∀ I ∈ A, (main I ∧ I.card ≤ n) ∧ Tree.OK t.ok I ∧ 2 ≤ I.card := by
    intro I v
    obtain ⟨y,z⟩ := mem_erase.mp v
    obtain ⟨b,o⟩ := mem_filter.mp z
    obtain ⟨t',k⟩ := fstMem.mp b
    have := t'.pos
    exact ⟨⟨t',k⟩,o,by by_contra! e;exact y (baseOnly t'.1 (by omega))⟩
  have size : A.card + 1 = (Tree.pack t.ok n).card := by
    let Y := (BES.Tree.forest n).filter (Tree.OK t.ok)
    have eq : Y.image key = Tree.pack t.ok n := by
      ext p
      simp only [Y,mem_image,mem_filter,fstMem,packMem];tauto
    have k : ({Tree.seed} : Shape) ∈ Y :=
      mem_filter.mpr ⟨fstMem.mpr ⟨rootMain,by rw [card_singleton];omega⟩,by simpa [Tree.OK] using t.seedOK⟩
    rw [← eq,keyCount Y (fun _ m => (fstMem.mp (mem_filter.mp m).1).1)]
    exact card_erase_add_one k
  have d : Disjoint A (fail t.ok n) := by
    apply disjoint_left.mpr
    intro I i j
    exact (failMem.mp j).2.2 ((ok I i).2.1 _ (ok I i).1.1.mem)
  have req : ∀ I ∈ A ∪ fail t.ok n, t.Billable I := by
    intro I i
    rcases mem_union.mp i with b|b
    · obtain ⟨⟨v,y⟩,o,r⟩ := ok I b
      exact ⟨⟨qry.mpr ⟨⟨v,rfl⟩,fun _ k => o _ (mem_erase.mp k).2⟩,y,runsAll w y⟩,r,fun _ => o _ v.mem⟩
    obtain ⟨⟨v,y⟩,o,_⟩ := failMem.mp b
    have := g I b
    exact ⟨⟨qry.mpr ⟨⟨v,rfl⟩,o⟩,y,runsAll w y⟩,by omega,by omega⟩
  have inc := income (Ξ:=Ξ) (C:=C) (E:=E) a h t _ req
  have pr : ∀ I ∈ A, bank Ξ C E (t.point I) = 300 := by
    intro I i
    have b := req I (mem_union_left _ i)
    exact b.1.pay a h hm b.2.1 ((ok I i).2.1 _ b.1.key.mem)
  rw [sum_union d,sum_congr rfl pr,sum_const,smul_eq_mul] at inc
  have lost := deficit t.ok n g
  have z : (∑ I ∈ fail t.ok n, charge I.card) * (2*Rec.cumulative n) ≤
      ∑ I ∈ fail t.ok n, bank Ξ C E (t.point I) := by
    rw [sum_mul]
    apply sum_le_sum
    intro I i
    have b := (req I (mem_union_right _ i)).1
    have v := g _ i
    have no := b.missFree a h hm (by omega) (fun _ => u) (failMem.mp i).2.2
    exact le_trans (Nat.mul_le_mul_left _ (show 2*Rec.cumulative n ≤ factor m from Nat.le_succ _))
      (b.missingPay a h hm c x f v no)
  rw [mul_left_comm] at z
  unfold coins
  change 150*(2*Rec.cumulative n+1) ≤ _
  omega

theorem perBranch (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) (c : coherent Ξ)
    (x : t ∈ Ξ) (f : Guard L C E) :
    150*factor m ≤ coins Ξ C E t + 300 + (if t.Big then 150 else 0) := by
  obtain ⟨j,l,r,v,e⟩ := chooseStop t.ok (show 2 ≤ 3*m by omega)
  by_cases z : stop t.ok j
  · have u : 150*factor m ≤ coins Ξ C E t := by
      by_cases y : j=2
      · subst j;exact shortPaid a h hm x z
      exact paidMiss a h hm c x f (by omega) r v z
    omega
  have eq := e.resolve_right z
  subst j
  have b : runs t.ok (3*m+1) := by
    intro i p k
    by_cases y : i=3*m
    · rwa [y]
    exact v i p (by omega)
  rw [ite_eq_left (show t.Big from b.down (by omega))]
  have := fullPay a h hm c x f b
  omega

end Model
end
end BES.Ten
end
