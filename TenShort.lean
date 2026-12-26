module
public import TenBank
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

lemma secondQ (t : Model m L) : (query t.ok 2).card = 2 := by
  have u : (query t.ok 2).card ≤ Rec.f 2 1 := by rw [← countF (by decide : 1 ≤ 2)];exact card_le_card (filter_subset _ _)
  change (query t.ok 2).card ≤ 2 at u
  have y := growth t.ok 1
  rw [(start t.seedOK).1] at y
  exact Nat.le_antisymm u y

lemma twoReq (hm : 2 ≤ m) (y : U ∈ query t.ok 2) : t.Req U 2 :=
  ⟨y,by omega,fun _ _ _ => by omega⟩

lemma shortPaid (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (x : t ∈ Ξ) (z : stop t.ok 2) : 150*factor m ≤ coins Ξ C E t := by
  have b := (firstBox a t.first).1
  have c : t.small.card = 2 := (firstBox a t.first).2
  have eq : (query t.ok 2).image t.point = t.small := by
    refine eq_of_subset_of_card_le (fun _ y => ?_) ?_
    · obtain ⟨I,u,rfl⟩ := mem_image.mp y
      exact (twoReq hm u).gap a h
    rw [card_image_of_injOn,c,t.secondQ]
    exact fun _ u _ v e => (twoReq hm u).unique (twoReq hm v) a h e
  have y : ∀ p ∈ t.small, early Ξ p := by
    intro p u
    rw [← eq] at u
    obtain ⟨I,g,rfl⟩ := mem_image.mp u
    exact ⟨t,x,I,twoReq hm g,rfl⟩
  have goal : 150 ≤ ∑ p ∈ t.small, low Ξ C E p := by
    by_cases ex : Ext L (t.R ∪ t.D) 5
    · obtain ⟨I,g⟩ := card_pos.mp (show 0 < (miss t.ok 2).card from z)
      obtain ⟨v,n⟩ := mem_filter.mp g
      have w := twoReq hm v
      have k : t.point I ∈ t.small := w.gap a h
      have r := y _ k
      have nn : t.point I ∉ near L := w.missFree a h hm le_rfl (by omega) n
      have e : mark L (t.point I) = t.R ∪ t.D := markEq a b k
      have l := single_le_sum (f:=low Ξ C E) (fun _ _ => Nat.zero_le _) k
      rwa [low,ite_eq_left ⟨r,nn⟩,e,ite_eq_left ex] at l
    refine (fair75 C E c).symm.le.trans (sum_le_sum ?_)
    intro p m
    have n : p ∉ near L := by
      intro v
      obtain ⟨D,_,_,_,w⟩ := nearExt a b m v
      exact ex ⟨_,w,subset_union_left⟩
    rw [low,ite_eq_left ⟨y _ m,n⟩,markEq a b m,ite_eq_right ex]
  exact (Nat.mul_le_mul_right _ goal).trans (Nat.le_add_right _ _)

lemma paidMiss (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (c : coherent Ξ) (x : t ∈ Ξ) (f : Guard L C E) (l : 3 ≤ j)
    (r : j ≤ 3*m) (w : runs t.ok j) (s : stop t.ok j) :
    150*factor m ≤ coins Ξ C E t := by
  let A := (miss t.ok j).filter (fun I => t.point I ∉ near L)
  have req : ∀ I ∈ miss t.ok j, t.Req I j := fun _ m => ⟨(mem_filter.mp m).1,r,w⟩
  have cost : A.card * (charge j * factor m) ≤ pot Ξ C E t := by
    have ok : ∀ I ∈ A, t.Billable I := fun _ v =>
      bill (req _ (mem_filter.mp v).1) (by omega) (by omega)
    apply le_trans _ (income a h t A ok)
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun _ v => (req _ (mem_filter.mp v).1).missingPay a h hm c x f l (mem_filter.mp v).2
  have size : 150 ≤ A.card * charge j := by
    have no : (j=3 → 4 ≤ (Tree.pack t.ok 3).card) → A = miss t.ok j := by
      intro b
      exact filter_true_of_mem fun _ v => (req _ v).missFree a h hm (by omega) b (mem_filter.mp v).2
    by_cases e : j=3
    · subst j
      rw [show charge 3 = 30 from rfl]
      change 5 ≤ (miss t.ok 3).card at s
      by_cases k : 4 ≤ (Tree.pack t.ok 3).card
      · rw [no (fun _ => k)];omega
      have v := smallRows t.seedOK w le_rfl
      have p : (Tree.pack t.ok 3).card = (Tree.pack t.ok 2).card + (success t.ok 3).card := stepPack t.ok 2
      have u := partitionQ t.ok 3
      have b := (realize a h (t.validPack (show 2 ≤ 3*m by omega)) (by omega)).box
      rw [v.2.1] at b
      have one : ((miss t.ok 3).filter (fun I => t.point I ∈ near L)).card ≤ 1 := by
        apply card_le_one.mpr
        intro I i J j
        have aux : ∀ Y ∈ (miss t.ok 3).filter (fun I => t.point I ∈ near L),
            t.Req Y 3 ∧ t.point Y ∈ allP (t.zone 2) ∧ Blocked L (t.point Y) := by
          intro Y y
          obtain ⟨g,m⟩ := mem_filter.mp y
          have z := req Y g
          exact ⟨z,allMono (z.inc le_rfl) (z.box a h).2,
            obstacle a (z.shadowFree a h hm (by decide)) (mem_filter.mp g).2 m⟩
        obtain ⟨i',g,d⟩ := aux I i
        obtain ⟨j',g',d'⟩ := aux J j
        exact i'.unique j' a h (blockOne a b (fun _ => zoneT a t 2) g g' d d'
          (i'.shadowFree a h hm (by decide)))
      have eq : ((miss t.ok 3).filter (fun I => t.point I ∈ near L)).card + A.card = (miss t.ok 3).card :=
        card_filter_add_card_filter_not (s:=miss t.ok 3) (fun I => t.point I ∈ near L)
      omega
    rw [no (by omega),charge,ite_eq_right (by omega),ite_eq_right e]
    rw [stop,ite_eq_right (by omega),ite_eq_right e] at s
    omega
  unfold coins
  rw [← mul_assoc] at cost
  exact le_trans ((Nat.mul_le_mul_right _ size).trans cost) (Nat.le_add_left _ _)

end Model
end
end BES.Ten
end
