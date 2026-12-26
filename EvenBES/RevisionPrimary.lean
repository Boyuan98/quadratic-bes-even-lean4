module
public import RevisionRequest
@[expose] public section
/-!
Sections 10.2 and 10.3. Count only the requests made by this
primary before the first stopping row. These arguments adapt
TenShort and TenFull to the smaller pointwise payments.
-/
namespace BES.Revision.Sparse
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open BES.Tree BES.Ten BES.Ten.Model
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α}
  {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}
  {U W₀ P₀ I₀ J₀ : Shape} {x y z : Node}
  {t v : Model m L} {Ξ : Finset (Model m L)}

lemma atGaps (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (x : t ∈ Ξ) (z : stop t.ok 2) : 150*factor m ≤ proceeds Ξ C E t := by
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
  have goal : 150 ≤ ∑ p ∈ t.small, Model.low Ξ C E p := by
    by_cases ex : Ext L (t.R ∪ t.D) 5
    · obtain ⟨I,g⟩ := card_pos.mp (show 0 < (miss t.ok 2).card from z)
      obtain ⟨v,n⟩ := mem_filter.mp g
      have w := twoReq hm v
      have k : t.point I ∈ t.small := w.gap a h
      have r := y _ k
      have nn : t.point I ∉ near L := w.missFree a h hm le_rfl (by omega) n
      have e : mark L (t.point I) = t.R ∪ t.D := markEq a b k
      have l := single_le_sum (f:=Model.low Ξ C E) (fun _ _ => Nat.zero_le _) k
      rwa [Model.low,ite_eq_left ⟨r,nn⟩,e,ite_eq_left ex] at l
    refine (fair75 C E c).symm.le.trans (sum_le_sum ?_)
    intro p m
    have n : p ∉ near L := by
      intro v
      obtain ⟨D,_,_,_,w⟩ := nearExt a b m v
      exact ex ⟨_,w,subset_union_left⟩
    rw [Model.low,ite_eq_left ⟨y _ m,n⟩,markEq a b m,ite_eq_right ex]
  exact (Nat.mul_le_mul_right _ goal).trans (Nat.le_add_right _ _)

lemma atStop (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (c : coherent Ξ) (x : t ∈ Ξ) (l : 3 ≤ j)
    (r : j ≤ 3*m) (w : runs t.ok j) (s : stop t.ok j) :
    150*factor m ≤ proceeds Ξ C E t := by
  let A := (miss t.ok j).filter (fun I => t.point I ∉ near L)
  have req : ∀ I ∈ miss t.ok j, t.Req I j := fun _ m => ⟨(mem_filter.mp m).1,r,w⟩
  have cost : A.card * (charge j * factor m) ≤ fund Ξ C E t := by
    have ok : ∀ I ∈ A, t.Billable I := fun _ v =>
      bill (req _ (mem_filter.mp v).1) (by omega) (by omega)
    apply le_trans _ (sumPoints a h t A ok)
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun _ v => laterCredit (req _ (mem_filter.mp v).1) a h hm c x l (mem_filter.mp v).2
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
  unfold proceeds
  rw [← mul_assoc] at cost
  exact le_trans ((Nat.mul_le_mul_right _ size).trans cost) (Nat.le_add_left _ _)

lemma atEnd (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) (c : coherent Ξ)
    (x : t ∈ Ξ) (w : runs t.ok (3*m+1)) :
    150*factor m ≤ proceeds Ξ C E t + 450 := by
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
  have inc := sumPoints (Ξ:=Ξ) (C:=C) (E:=E) a h t _ req
  have pr : ∀ I ∈ A, credit Ξ C E (t.point I) = 300 := by
    intro I i
    have b := req I (mem_union_left _ i)
    exact filled b.1 a h hm b.2.1 ((ok I i).2.1 _ b.1.key.mem)
  rw [sum_union d,sum_congr rfl pr,sum_const,smul_eq_mul] at inc
  have lost := deficit t.ok n g
  have z : (∑ I ∈ fail t.ok n, charge I.card) * (2*Rec.cumulative n) ≤
      ∑ I ∈ fail t.ok n, credit Ξ C E (t.point I) := by
    rw [sum_mul]
    apply sum_le_sum
    intro I i
    have b := (req I (mem_union_right _ i)).1
    have v := g _ i
    have no := b.missFree a h hm (by omega) (fun _ => u) (failMem.mp i).2.2
    exact le_trans (Nat.mul_le_mul_left _ (show 2*Rec.cumulative n ≤ factor m from Nat.le_succ _))
      (laterCredit b a h hm c x v no)
  rw [mul_left_comm] at z
  unfold proceeds
  change 150*(2*Rec.cumulative n+1) ≤ _
  omega

theorem perPrimary (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) (c : coherent Ξ)
    (x : t ∈ Ξ) :
    150*factor m ≤ proceeds Ξ C E t + 300 + (if t.Big then 150 else 0) := by
  obtain ⟨j,l,r,v,e⟩ := chooseStop t.ok (show 2 ≤ 3*m by omega)
  by_cases z : stop t.ok j
  · have u : 150*factor m ≤ proceeds Ξ C E t := by
      by_cases y : j=2
      · subst j;exact atGaps a h hm x z
      exact atStop a h hm c x (by omega) r v z
    omega
  have eq := e.resolve_right z
  subst j
  have b : runs t.ok (3*m+1) := by
    intro i p k
    by_cases y : i=3*m
    · rwa [y]
    exact v i p (by omega)
  rw [ite_eq_left (show t.Big from b.down (by omega))]
  have := atEnd (C:=C) (E:=E) a h hm c x b
  omega

end
end BES.Revision.Sparse
end
