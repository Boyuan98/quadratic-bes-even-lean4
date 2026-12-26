module
public import ElevenCharge
@[expose] public section
namespace BES.Ten
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}

set_option maxHeartbeats 1600000

lemma shadowKills (a : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E) (h : B ∈ E)
    (u : p ∈ allP B) (v : Witness L p 1) (w : q ∈ allP B) : tailFee m L q = 0 := by
  have b := f.six.block _ h
  have n : ¬ Deep m L q := fun z => deepOdd a hm f.ll b (.inr rfl)
    (f.bl h Subset.rfl) w z u (.inl v)
  have l : ¬ Long L q := by
    rintro ⟨W,g,k,_⟩
    have ne : p ≠ q := by
      rintro rfl
      exact freeShadow f.clean g k (.inr rfl) ((shOne f.clean.a).mpr v)
    obtain ⟨T,t,r⟩ := getBox v
    have z := f.bl h t.sub
    have y := f.bl h g.sub
    have j := apartOn f.a b (liftBox t f.ll) (liftBox g f.ll) z y (by decide) ne u r w (lock k)
    exact Box.forbid f.a (Box.add f.a b (liftBox t f.ll) z (by decide) u r).1
      (liftBox g f.ll) (disjoint_union_left.mpr ⟨y,j⟩) rfl (allMono subset_union_left w) (lock k)
  simp [tailFee,fee,l,n]

lemma nearKills (a : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E) (h : B ∈ E)
    (l : 3 ≤ (meet B C).card) (u : p ∈ allP B) (v : p ∈ near M) (w : q ∈ allP B) :
    tailFee m L q = 0 := by
  have nl : ¬ Long L q := bLong f h l u v w
  have n : ¬ Deep m L q := by
    intro z
    obtain ⟨r,k,d,_⟩ := extra l p p
    obtain ⟨x,A,g,y⟩ := mem_filter.mp k
    have b := f.six.block _ h
    obtain ⟨W,t,_,dis,wp⟩ := shortAt f.a b (f.aa g) (f.ab g h).symm rfl x y
      f.six.sub (f.six.sep _ h) u v (.inl d.symm)
    obtain ⟨_,_,tt⟩ := z.2.2.2
    apply tallOther a hm tt f.ll b (f.bl h Subset.rfl) w (.inr rfl) t
      (disjoint_union_left.mp dis).1 rfl (by decide) u wp
    by_cases ne : q ≠ p
    · exact .inl ne
    have eq := not_ne_iff.mp ne
    subst q
    right
    by_contra bad
    obtain ⟨e,i,j⟩ := not_disjoint_iff.mp bad
    have sub : W ⊆ L := (eq_of_subset_of_card_le (singleton_subset_iff.mpr i)
      (by rw [t.c,card_singleton])) ▸ singleton_subset_iff.mpr j
    exact z.1 (nr.mpr (.inl (Box.wit (show Box L W 1 from ⟨sub,t.t,t.c⟩) wp)))
  simp [tailFee,fee,nl,n]

theorem budgetB (a : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E) (h : B ∈ E) :
    ∑ p ∈ allP B, costB m L C E p ≤ 1500 := by
  have b := f.six.block _ h
  have size : (allP B).card = 28 := b.count
  have midC := bHit f h (j:=3) (r:=2) (by decide) rfl
  by_cases few : (meet B C).card < 3
  · have all := sum_le_sum (s:=allP B) fun p _ => show costB m L C E p ≤
        fee (p ∈ near L) 150 + fee (Witness L p 3) 150 + tailFee m L p + fee (inside C p) 150 by
          have := capB (m:=m) (L:=L) (C:=C) (E:=E) (p:=p)
          unfold costB fee at *
          split_ifs at * <;> omega
    simp only [sum_add_distrib,sumFee] at all
    change _ ≤ 150*cnt (allP B) (· ∈ near L) + _ + _ + _ at all
    have ec : cnt (allP B) (inside C) = (meet B C).card := rfl
    have tc := sum_le_sum (s:=allP B) fun p _ => tailBound (m:=m) (L:=L) (p:=p)
    rw [sum_const,smul_eq_mul,size] at tc
    by_cases y : 1 ≤ (meet B C).card
    · have := bShort f h y
      omega
    have s := bHit f h (j:=1) (r:=6) (by decide) rfl
    have t := bHit f h (j:=2) (r:=3) (by decide) rfl
    have ll : cnt (allP B) (· ∈ near L) ≤ cnt (allP B) (fun p => Witness L p 1) +
        cnt (allP B) (fun p => Witness L p 2) := cntOr (fun _ => nr.mp)
    by_cases z : 0 < cnt (allP B) (fun p => Witness L p 1)
    · obtain ⟨p,u,v⟩ := cntPos z
      rw [sum_eq_zero (fun _ w => shadowKills a hm f h u v w)] at all
      omega
    omega
  have l := Nat.le_of_not_gt few
  have sm := threeContact f.a b (bContact f h) rfl f.six.sub (f.six.sep _ h) l
  have ub := (lemma82 f.a b.sub b.t).2 b.c
  have uc : cnt (allP B) (· ∉ near B) ≤ 12 :=
    (cntBound (P:=allP B) (u:=fun p => p ∉ near B) (Z:=U B)
      (fun p x y => mem_sdiff.mpr ⟨x,y⟩)).trans ub
  have all := sum_le_sum (s:=allP B) fun p u => show costB m L C E p ≤
      fee (p ∈ near M) 150 + fee (Witness L p 3) 150 + tailFee m L p + fee (p ∉ near B) 100 by
        have y : p ∈ near L → p ∈ near M := fun z => nearMono f.four.sub z
        have j : fast C p → p ∈ near M := by
          rintro ⟨D,g,v⟩
          exact nearMono (f.four.block _ g).sub v
        have n := bNoDouble f h l u
        have o : p ∈ near B → fast E p := fun z => ⟨B,h,z⟩
        have t := capB (m:=m) (L:=L) (C:=C) (E:=E) (p:=p)
        unfold costB share fee at *
        simp only [show rich C E p from ⟨B,h,u,l⟩,true_and]
        split_ifs at * <;> first | omega | grind
  simp only [sum_add_distrib,sumFee] at all
  change _ ≤ 150*cnt (allP B) (· ∈ near M) + _ + _ + _ at all
  by_cases z : 0 < cnt (allP B) (· ∈ near M)
  · obtain ⟨p,u,v⟩ := cntPos z
    rw [sum_eq_zero (fun _ w => nearKills a hm f h l u v w)] at all
    omega
  have := tailSum a hm f.ll b (.inr rfl) (f.bl h Subset.rfl) (bLongLimit a hm f h l) (by omega)
  omega

end
end BES.Ten
end
