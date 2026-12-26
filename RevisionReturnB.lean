module
public import RevisionReturn
@[expose] public section
/-! The six-edge blocks of Lemma 8.3. The charging argument for
a large number of contacts uses only the hypotheses stated there.
An additional pair can replace the gap term even if a contact
is a shadow pair in the opposite four-edge block. -/
namespace BES.Revision.Return
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine Ten
open BES.Revision.Blocks
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y H M P L : Fam α}
  {p q r : Finset α} {i j n m b : ℕ} {C E : Finset (Fam α)}
  {l v : Finset α → Prop} {w : Finset α → ℕ}

set_option maxHeartbeats 1600000

lemma shadowNoLong (f : Frame G M L C E) (h : B ∈ E)
    (u : p ∈ allP B) (z : Witness L p 1) (y : q ∈ allP B) (a : Long L q) : False := by
  obtain ⟨W,g,k,_⟩ := a
  have b := f.six.block _ h
  have ne : p ≠ q := by
    rintro rfl
    exact freeShadow f.clean g k (.inr rfl) ((shOne f.clean.a).mpr z)
  obtain ⟨T,t,r⟩ := getBox z
  have d := f.bl h t.sub
  have e := f.bl h g.sub
  have j := apartOn f.a b (liftBox t f.ll) (liftBox g f.ll) d e (by decide) ne u r y (lock k)
  exact Box.forbid f.a (Box.add f.a b (liftBox t f.ll) d (by decide) u r).1
    (liftBox g f.ll) (disjoint_union_left.mpr ⟨e,j⟩) rfl (allMono subset_union_left y) (lock k)

lemma largeB (f : Frame G M L C E) (h : B ∈ E) (d : Rules L C E l v w)
    (z : 3 ≤ (meet B C).card) (u : p ∈ allP B) :
    bTotal C E w p ≤ fee (p ∈ near M) 150 + fee (Gap L p) 150 +
      fee (l p) 30 + fee (v p) 3 + fee (p ∉ near B) 100 := by
  have y : p ∈ near L → p ∈ near M := fun x => nearMono f.four.sub x
  have j : fast C p → p ∈ near M := by
    rintro ⟨D,g,t⟩
    exact nearMono (f.four.block _ g).sub t
  have n := bNoDouble f h z u
  have o : p ∈ near B → fast E p := fun x => ⟨B,h,x⟩
  have t := d.cover p
  have bound : fee (p ∈ near L) 150 + fee (inside C p) (150 - Ten.share C E p) ≤
      fee (p ∈ near M) 150 + fee (p ∉ near B) 100 := by
    unfold Ten.share fee
    simp only [show rich C E p from ⟨B,h,u,z⟩,true_and]
    split_ifs <;> first | omega | grind
  unfold bTotal
  omega

/-- For at most two contacts, either there are at most two contact
    and short pairs in all (counted with multiplicity), or there
    are at most seven and there is no long pair. -/
lemma fewBound (f : Frame G M L C E) (h : B ∈ E) (few : (meet B C).card < 3) :
    cnt (allP B) (· ∈ near L) + (meet B C).card ≤ 2 ∨
    (cnt (allP B) (· ∈ near L) + (meet B C).card ≤ 7 ∧ ∀ q ∈ allP B, ¬ Long L q) := by
  have s := bHit f h (j:=1) (r:=6) (by decide) rfl
  have t := bHit f h (j:=2) (r:=3) (by decide) rfl
  have nearCount : cnt (allP B) (· ∈ near L) ≤ cnt (allP B) (fun p => Witness L p 1) +
      cnt (allP B) (fun p => Witness L p 2) := cntOr (fun _ => nr.mp)
  by_cases z : 0 < cnt (allP B) (fun p => Witness L p 1)
  · obtain ⟨p,u,y⟩ := cntPos z
    refine Or.inr ⟨?_,fun q i => shadowNoLong f h u y i⟩
    by_cases a : (meet B C).card = 0
    · omega
    have := bShort f h (by omega)
    omega
  by_cases a : (meet B C).card = 0
  · left;omega
  obtain ⟨p,m⟩ := card_pos.mp (show 0 < (meet B C).card by omega)
  obtain ⟨x,A,w,y⟩ := mem_filter.mp m
  have b := (Box.add f.a (f.six.block _ h) (f.aa w) (f.ab w h).symm (by decide) x y).1
  have none : cnt (allP B) (fun q => Witness L q 2) = 0 := by
    apply cntZero
    intro q u e
    obtain ⟨W,c,r⟩ := getBox e
    exact Box.forbid f.a b (liftBox c f.ll)
      (disjoint_union_left.mpr ⟨f.bl h c.sub,f.al w c.sub⟩) rfl (allMono subset_union_left u) r
  left;omega

theorem casesI (f : Frame G M L C E) (h : B ∈ E) {ρ : Pay α} (fair : Fair ρ) :
    ∑ p ∈ allP B, bCost C L ρ B p ≤
      if (meet B C).card < 3 then 245 else if 0 < cnt (allP B) (· ∈ near M) then 311 else 312 := by
  have b := f.six.block _ h
  have size : (allP B).card = 28 := b.count
  have midC : ∑ p ∈ allP B, mid L ρ p ≤ 28 := by
    have l := bHit f h (j:=3) (r:=2) (by decide) rfl
    have m : ∀ p ∈ allP B, mid L ρ p ≤ fee (Witness L p 3) 28 := by
      intro p _
      by_cases x : mid L ρ p = 0
      · rw [x];exact Nat.zero_le _
      obtain ⟨s,y⟩ := midSpec x
      rw [fee,ite_eq_left (s.wit (lock y))]
      exact midBound fair
    have := sum_le_sum m
    rw [sumFee] at this
    omega
  have farC : ∑ p ∈ allP B, far L p ≤ 56 := by
    have z := sum_le_sum (s:=allP B) (fun p _ => farBound (G:=L) (p:=p))
    rw [sum_const,smul_eq_mul,size] at z
    exact z
  unfold bCost Seven.score
  simp only [sum_add_distrib]
  by_cases few : (meet B C).card < 3
  · rw [ite_eq_left few]
    have bc := sum_le_sum (s:=allP B) (fun p _ =>
      show bPay C L B p ≤ fee (inside C p) 31 by simp [bPay,fee,few])
    rw [sumFee] at bc
    change _ ≤ 31*(meet B C).card at bc
    have lc := sum_le_sum (s:=allP B) (fun p _ => lightLe f.clean.a p)
    rw [sumFee] at lc
    change _ ≤ 31*cnt (allP B) (· ∈ near L) at lc
    rcases fewBound f h few with a|⟨a,quiet⟩
    · omega
    have off : ∀ p ∈ allP B, far L p = 0 := by
      intro p u
      by_contra bad
      exact quiet p u (farSpec bad)
    rw [sum_congr rfl off,sum_const,smul_eq_mul]
    omega
  rw [ite_eq_right few]
  have l := Nat.le_of_not_gt few
  have sm := threeContact f.a b (bContact f h) rfl f.six.sub (f.six.sep _ h) l
  have ub := (lemma82 f.a b.sub b.t).2 b.c
  have ucnt : cnt (allP B) (· ∉ near B) ≤ 12 := by
    exact (cntBound (P:=allP B) (u:=fun p => p ∉ near B) (Z:=U B) (fun p x y => mem_sdiff.mpr ⟨x,y⟩)).trans ub
  have fm : ∀ p, fast C p → p ∈ near M := by
    rintro p ⟨D,g,v⟩
    exact nearMono (f.four.block _ g).sub v
  by_cases pos : 0 < cnt (allP B) (· ∈ near M)
  · rw [ite_eq_left pos]
    obtain ⟨q,w,v⟩ := cntPos pos
    have cost : ∀ p ∈ allP B, light L p + far L p + bPay C L B p ≤
        fee (p ∈ near M) 31 + fee (p ∉ near B) 21 := by
      intro p m
      have zero : far L p = 0 := by
        by_contra bad
        exact bLong f h l w v m (farSpec bad)
      have e := lightLe f.clean.a p
      have y : p ∈ near L → p ∈ near M := fun x => nearMono f.four.sub x
      have j := fm p
      have n := bNoDouble f h l m
      rw [zero]
      unfold fee at *
      unfold bPay
      simp only [or_iff_right few]
      split_ifs <;> first | omega | grind
    have z := sum_le_sum cost
    simp only [sum_add_distrib,sumFee] at z
    change _ ≤ 31*cnt (allP B) (· ∈ near M) + 21*cnt (allP B) (· ∉ near B) at z
    omega
  rw [ite_eq_right pos]
  have cost : ∀ p ∈ allP B, light L p + far L p + bPay C L B p ≤ 2 + fee (p ∉ near B) 19 := by
    intro p m
    have n : p ∉ near M := by
      intro g
      apply pos
      exact positive m g
    have j := mt (fm p) n
    have o : p ∉ near L := fun g => n (nearMono f.four.sub g)
    have e := lightLe f.clean.a p
    simp only [fee,o,ite_false] at e
    simp only [bPay,Seven.far,fee,few,j,false_or,ite_false]
    split_ifs <;> omega
  have z := sum_le_sum cost
  simp only [sum_add_distrib,sumFee,sum_const,smul_eq_mul,size] at z
  omega

theorem sixBudgetI (f : Frame G M L C E) (h : B ∈ E) {ρ : Pay α} (fair : Fair ρ) :
    ∑ p ∈ allP B, bCost C L ρ B p ≤ 312 :=
  (casesI f h fair).trans (by split_ifs <;> omega)

theorem casesII (a : Condition m G) (hm : 2 ≤ m) (f : Frame G M L C E)
    (h : B ∈ E) (d : Rules L C E l v w) :
    ∑ p ∈ allP B, bTotal C E w p ≤
      if (meet B C).card < 3 then 1290 else if 0 < cnt (allP B) (· ∈ near M) then 1500 else 1440 := by
  have b := f.six.block _ h
  have size : (allP B).card = 28 := b.count
  have gap : cnt (allP B) (Gap L) < 2 :=
    lt_of_le_of_lt (cntMono (fun _ _ k => k.1.1.wit (lock k.1.2)))
      (bHit f h (j:=3) (r:=2) (by decide) rfl)
  have vl : cnt (allP B) v ≤ 28 := size ▸ card_le_card (filter_subset _ _)
  have ll : cnt (allP B) l ≤ 28 := size ▸ card_le_card (filter_subset _ _)
  have excl : 0 < cnt (allP B) v → cnt (allP B) l = 0 ∧ cnt (allP B) (Gap L) = 0 := by
    intro hv
    obtain ⟨p,u,y⟩ := cntPos hv
    have t := d.six B h p u y
    exact ⟨cntZero (fun q m => (t q m).2.2),cntZero (fun q m => (t q m).2.1)⟩
  by_cases few : (meet B C).card < 3
  · rw [ite_eq_left few]
    have all := sum_le_sum (s:=allP B) fun p _ => show bTotal C E w p ≤
        fee (p ∈ near L) 150 + fee (Gap L p) 150 + fee (l p) 30 + fee (v p) 3 +
          fee (inside C p) 150 from
        Nat.add_le_add (d.cover p) (by unfold fee;split <;> omega)
    simp only [sum_add_distrib,sumFee] at all
    change _ ≤ 150*cnt (allP B) (· ∈ near L) + _ + _ + _ + 150*(meet B C).card at all
    rcases fewBound f h few with t|⟨t,no⟩
    · omega
    have nl : cnt (allP B) l = 0 := cntZero fun q i j => no q i (d.longs q j)
    omega
  rw [ite_eq_right few]
  have k := Nat.le_of_not_gt few
  have sm := threeContact f.a b (bContact f h) rfl f.six.sub (f.six.sep _ h) k
  have ub := (lemma82 f.a b.sub b.t).2 b.c
  have uc : cnt (allP B) (· ∉ near B) ≤ 12 :=
    (cntBound (P:=allP B) (u:=fun p => p ∉ near B) (Z:=U B)
      (fun p x y => mem_sdiff.mpr ⟨x,y⟩)).trans ub
  have all := sum_le_sum (s:=allP B) fun _ u => largeB f h d k u
  simp only [sum_add_distrib,sumFee] at all
  change _ ≤ 150*cnt (allP B) (· ∈ near M) + _ + _ + _ + 100*cnt (allP B) (· ∉ near B) at all
  have upper : cnt (allP B) l ≤ 3 :=
    (cntMono (fun p _ y => bothOfLong (d.longs p y))).trans (sixBlock a hm f h (by omega))
  by_cases z : 0 < cnt (allP B) (· ∈ near M)
  · rw [ite_eq_left z]
    obtain ⟨p,u,y⟩ := cntPos z
    have nl : cnt (allP B) l = 0 := cntZero fun q i j => bLong f h k u y i (d.longs q j)
    omega
  rw [ite_eq_right z]
  omega

theorem sixBudget (a : Condition m G) (hm : 2 ≤ m) (f : Frame G M L C E)
    (h : B ∈ E) (d : Rules L C E l v w) :
    ∑ p ∈ allP B, bTotal C E w p ≤ 1500 :=
  (casesII a hm f h d).trans (by split_ifs <;> omega)

end
end BES.Revision.Return
end
