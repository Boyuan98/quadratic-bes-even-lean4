module
public import EightTen
@[expose] public section
namespace BES.Eight
open Seven Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k : ℕ}

set_option maxHeartbeats 1600000
omit [DecidableEq α] in
lemma cntOr {u v w : Finset α → Prop} (h : ∀ p, u p → v p ∨ w p) : cnt P u ≤ cnt P v + cnt P w := by
  unfold cnt
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro p m
  obtain ⟨x,y⟩ := mem_filter.mp m
  exact mem_union.mpr ((h p y).imp (fun z => mem_filter.mpr ⟨x,z⟩) (fun z => mem_filter.mpr ⟨x,z⟩))
omit [DecidableEq α] in
lemma cntBound {u : Finset α → Prop} (h : ∀ p ∈ P, u p → p ∈ Z) : cnt P u ≤ Z.card := by
  apply card_le_card
  intro p m
  exact h p (mem_filter.mp m).1 (mem_filter.mp m).2
omit [DecidableEq α] in
lemma positive {u : Finset α → Prop} (h : p ∈ P) (x : u p) : 0 < cnt P u := card_pos.mpr ⟨p,mem_filter.mpr ⟨h,x⟩⟩
variable {I C E : Finset (Fam α)}

def bPay (C : Finset (Fam α)) (L B : Fam α) (p : Finset α) :=
  if inside C p then
    if (meet B C).card < 3 ∨ fast C p then 31 else
    if p ∈ near B then 0 else if Long L p then 19 else 21
  else 0
def bCost (C : Finset (Fam α)) (L : Fam α) (ρ : Pay α) (B : Fam α) (p : Finset α) :=
  score L ρ p + bPay C L B p
lemma bNoDouble (f : Frame G M L C E) (h : B ∈ E) (l : 3 ≤ (meet B C).card)
    (u : p ∈ allP B) (v : p ∈ near L) (g : fast C p) : False := by
  obtain ⟨r,m,d,_⟩ := extra l p p
  obtain ⟨x,A,k,y⟩ := mem_filter.mp m
  have b := f.six.block _ h
  obtain ⟨D,j,z⟩ := g
  obtain ⟨X,s,sx,xs,i⟩ := shortAt f.a b (f.aa k) (f.ab k h).symm rfl x y
    f.ll (f.bl h Subset.rfl) u v (.inl d.symm)
  obtain ⟨Y,t,sy,ys,o⟩ := shortAt f.a b (f.aa k) (f.ab k h).symm rfl x y
    (f.aa j).sub (f.ab j h).symm u z (.inl d.symm)
  have w := (Box.add f.a b (f.aa k) (f.ab k h).symm (by decide) x y).1
  have sep : Disjoint X Y := Disjoint.mono sx sy (f.four.sep D j).symm
  exact Box.forbid f.a (Box.add f.a w s xs (by decide) (allMono subset_union_left u) i).1 t
    (disjoint_union_left.mpr ⟨ys,sep⟩) rfl (allMono (subset_union_left.trans subset_union_left) u) o

lemma lightLe (a : Adm 12 L) (p : Finset α) : light L p ≤ fee (p ∈ near L) 31 := by
  have := @shNear _ _ L a.1 p
  unfold light fee
  split_ifs <;> first | omega | grind
lemma bBudget (f : Frame G M L C E) (h : B ∈ E) {ρ : Pay α} (fair : Fair ρ) :
    ∑ p ∈ allP B, bCost C L ρ B p ≤ 316 := by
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
  · have bc := sum_le_sum (s:=allP B) (fun p _ =>
      show bPay C L B p ≤ fee (inside C p) 31 by simp [bPay,fee,few])
    rw [sumFee] at bc
    change _ ≤ 31*(meet B C).card at bc
    have lc := sum_le_sum (s:=allP B) (fun p _ => lightLe f.clean.a p)
    rw [sumFee] at lc
    change _ ≤ 31*cnt (allP B) (· ∈ near L) at lc
    by_cases z : 1 ≤ (meet B C).card
    · have := bShort f h z
      omega
    have n := bHit f h (j:=1) (r:=6) (by decide) rfl
    have m := bHit f h (j:=2) (r:=3) (by decide) rfl
    have ll : cnt (allP B) (· ∈ near L) ≤ cnt (allP B) (fun p => Witness L p 1) + cnt (allP B) (fun p => Witness L p 2) := by
      exact cntOr (fun _ => nr.mp)
    omega
  have l := Nat.le_of_not_gt few
  have sm := threeContact f.a b (bContact f h) rfl f.six.sub (f.six.sep _ h) l
  have ub := (lemma82 f.a b.sub b.t).2 b.c
  have ucnt : cnt (allP B) (· ∉ near B) ≤ 12 := by
    exact (cntBound (P:=allP B) (u:=fun p => p ∉ near B) (Z:=U B) (fun p x y => mem_sdiff.mpr ⟨x,y⟩)).trans ub
  have fm : ∀ p, fast C p → p ∈ near M := by
    rintro p ⟨D,g,v⟩
    exact nearMono (f.four.block _ g).sub v
  by_cases pos : 0 < cnt (allP B) (· ∈ near M)
  · obtain ⟨q,w,v⟩ := cntPos pos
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

end
end BES.Eight
end
