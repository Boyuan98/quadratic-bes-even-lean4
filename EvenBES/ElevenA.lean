module
public import ElevenB
@[expose] public section
namespace BES.Ten
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}

set_option maxHeartbeats 1200000

def partialPay (C E : Finset (Fam α)) (p : Finset α) := part C E p ∧ rich C E p

lemma aCases (f : Frame G M L C E) (x : A ∈ C) (u : p ∈ allP A) :
    let c := costA m L C E p
    c = 0 ∨ (single L E p ∧ c = 150) ∨ (full C E p ∧ c = 150) ∨
      (partialPay C E p ∧ c = 50) ∨
      (active L E p ∧ c ≤ 150 ∧ (¬ Ext L (mark L p) 5 →
        c ≤ fee (used L C E p) 75 + fee (oddEnd L C E p) 75)) ∨ c = tailFee m L p := by
  dsimp only
  by_cases h : inside E p
  · rw [costA,ite_eq_left h,share]
    split
    next y =>
      split
      next z => exact .inr (.inr (.inl ⟨⟨⟨h,y.2⟩,z⟩,rfl⟩))
      next z => exact .inr (.inr (.inr (.inl ⟨⟨⟨⟨h,y.2⟩,z⟩,y.1⟩,rfl⟩)))
    exact .inl rfl
  rw [costA,ite_eq_right h]
  by_cases n : p ∈ near L
  · exact .inr (.inl ⟨⟨h,noTwo f x u n⟩,by rw [cap,ite_eq_left n]⟩)
  by_cases y : Three L p (mark L p)
  · refine .inr (.inr (.inr (.inr (.inl ⟨⟨h,y⟩,capBound,fun e => ?_⟩))))
    rw [cap,ite_eq_right n,ite_eq_left y,ite_eq_left ⟨⟨⟨A,x,u⟩,h⟩,e⟩]
    exact min_le_right _ _
  exact .inr (.inr (.inr (.inr (.inr (by rw [cap,ite_eq_right n,ite_eq_right y])))))

lemma zeroTail (a : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E) (x : A ∈ C)
    (l : 0 < cnt (allP A) (active L E)) (u : p ∈ allP A) : tailFee m L p = 0 := by
  obtain ⟨q,w,v⟩ := cntPos l
  have n : ¬ Deep m L p := fun z => deepOdd a hm f.ll (f.aa x) (.inl rfl)
    (f.al x Subset.rfl) u z w (.inr (.inl (v.2.1.wit (lock v.2.2))))
  have o : ¬ Long L p := noLong f x w v u
  simp [tailFee,fee,n,o]

lemma manyA (a : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E) (x : A ∈ C)
    (l : 2 ≤ cnt (allP A) (active L E)) :
    (∑ p ∈ allP A, costA m L C E p) + 75*cnt (allP A) (mate C A) ≤ 450 := by
  have z := slots f x
  have t := multiToken f x l
  have k := oneMate f x
  have aux : ∀ j : ℕ, 75 ≤ j → (∀ p ∈ allP A, Atom L E p → 150 ≤ j) →
      (∑ p ∈ allP A, costA m L C E p) ≤ 75*cnt (allP A) (slot L C E) + j*cnt (allP A) (token L C E) := by
    intro j lo big
    rw [← sumFee,← sumFee,← sum_add_distrib]
    apply sum_le_sum
    intro p u
    rcases aCases (m:=m) f x u with h|⟨s,h⟩|⟨y,h⟩|⟨b,h⟩|⟨v,_,g⟩|h
    · omega
    · have := big p u (atomSingle f s)
      rw [show fee (token L C E p) j = j from ite_eq_left (.inl s : token L C E p)]
      omega
    · have := big p u (multiFull f x l u y)
      rw [show fee (token L C E p) j = j from ite_eq_left (.inr (.inl y) : token L C E p)]
      omega
    · rw [show fee (slot L C E p) 75 = 75 from ite_eq_left (.inl b.1.1 : slot L C E p)]
      omega
    · obtain ⟨q,w,n⟩ := alt l p
      have b := g (noExtend f x u v (mem_filter.mp w).1 (mem_filter.mp w).2 n)
      have y : used L C E p → slot L C E p := Or.inr
      have o : oddEnd L C E p → token L C E p := fun e => .inr (.inr e)
      unfold fee at b ⊢
      split_ifs at * <;> first | omega | grind
    rw [h,zeroTail a hm f x (by omega) u];omega
  by_cases h : 0 < cnt (allP A) (mate C A)
  · obtain ⟨q,u,v⟩ := cntPos (show 0 < cnt (allP A) (active L E) by omega)
    have y := quietMate f x u v h
    have := aux 75 le_rfl (fun p m e => (y p m e).elim)
    omega
  have := aux 150 (by decide) (fun _ _ _ => le_rfl)
  omega

lemma littleA (a : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E) (x : A ∈ C)
    (l : cnt (allP A) (active L E) ≤ 1) :
    (∑ p ∈ allP A, costA m L C E p) + 75*cnt (allP A) (mate C A) ≤ 450 := by
  have z := slots f x
  have k := oneMate f x
  have s := oneSingle f x
  have xy : cnt (allP A) (part C E) + cnt (allP A) (full C E) = cnt (allP A) (hitB C E) :=
    cntAdd (by intro p;unfold part full;tauto) (fun _ h g => h.2 g.2)
  have all : cnt (allP A) (hitB C E) + cnt (allP A) (used L C E) = cnt (allP A) (slot L C E) :=
    cntAdd (fun _ => Iff.rfl) (fun _ h g => g.1.1 h.1)
  have pp : cnt (allP A) (partialPay C E) ≤ cnt (allP A) (part C E) := cntMono fun _ _ m => m.1
  have quiet : Quiet A L E → cnt (allP A) (single L E) = 0 ∧
      (2 ≤ cnt (allP A) (hitB C E) → cnt (allP A) (full C E) = 0) := by
    intro h
    exact ⟨cntZero fun p m n => h p m (atomSingle f n),
      fun j => cntZero fun p m n => h p m (atomFull f x j m n)⟩
  have big : 3 ≤ cnt (allP A) (hitB C E) →
      cnt (allP A) (single L E) + cnt (allP A) (full C E) ≤ 1 := by
    intro h
    rw [cntAdd (w:=fun p => single L E p ∨ full C E p) (fun _ => Iff.rfl) (fun _ m n => m.1 n.1.1)]
    apply le_trans _ (threeContact f.a (f.aa x) (contactA f x) rfl f.rem (f.rA x) h)
    exact cntMono fun _ _ m => m.elim (remoteSingle f) (remoteFull f)
  have two := smallSY f x
  have estimate : ∀ j : ℕ, 75 ≤ j →
      (∀ p ∈ allP A, active L E p → Ext L (mark L p) 5 → 150 ≤ j) →
      (∑ p ∈ allP A, costA m L C E p) ≤ 150*cnt (allP A) (single L E) + 150*cnt (allP A) (full C E) +
      50*cnt (allP A) (partialPay C E) + j*cnt (allP A) (active L E) + 75*cnt (allP A) (used L C E) +
      ∑ p ∈ allP A, tailFee m L p := by
    intro j lo ext
    simp only [← sumFee,← sum_add_distrib]
    apply sum_le_sum
    intro p u
    rcases aCases (m:=m) f x u with h|⟨b,h⟩|⟨y,h⟩|⟨b,h⟩|⟨v,h,g⟩|h
    · omega
    · unfold fee;rw [ite_eq_left b];omega
    · unfold fee;rw [ite_eq_left y];omega
    · unfold fee;rw [ite_eq_left b];omega
    · unfold fee;rw [ite_eq_left v]
      by_cases e : Ext L (mark L p) 5
      · have := ext p u v e;omega
      have := g e
      unfold fee at this
      have lim : (if oddEnd L C E p then 75 else 0 : ℕ) ≤ 75 := by split <;> omega
      omega
    omega
  have bound := estimate 150 (by decide) (fun _ _ _ _ => le_rfl)
  by_cases v : 0 < cnt (allP A) (active L E)
  · have tail := sum_eq_zero (s:=allP A) (fun p u => zeroTail a hm f x v u)
    obtain ⟨q,w,y⟩ := cntPos v
    have u : cnt (allP A) (used L C E) ≤ 1 := le_trans (cntMono fun _ _ m => m.1) l
    have bound2 : (∑ p ∈ allP A, costA m L C E p) ≤ 150*cnt (allP A) (single L E) +
        150*cnt (allP A) (full C E) + 50*cnt (allP A) (partialPay C E) + 150*cnt (allP A) (active L E) := by
      simp only [← sumFee,← sum_add_distrib]
      apply sum_le_sum
      intro p i
      rcases aCases (m:=m) f x i with h|⟨b,h⟩|⟨b,h⟩|⟨b,h⟩|⟨b,h,_⟩|h
      · omega
      all_goals first | unfold fee;rw [ite_eq_left b];omega | rw [zeroTail a hm f x v i] at h;omega
    by_cases h : 0 < cnt (allP A) (mate C A)
    · obtain ⟨i,c⟩ := quiet (quietMate f x w y h)
      omega
    by_cases j : 3 ≤ cnt (allP A) (hitB C E) ∧ 0 < cnt (allP A) (partialPay C E) ∧
        0 < cnt (allP A) (single L E)
    · obtain ⟨p,o,r⟩ := cntPos j.2.1
      obtain ⟨t,g,b⟩ := cntPos j.2.2
      have := estimate 75 le_rfl fun _ m z e => (noStar a hm f x j.1 o r.2 m z e g b).elim
      omega
    omega
  have un : cnt (allP A) (used L C E) = 0 :=
    cntZero fun p m n => v (positive m n.1)
  by_cases g : ∃ p ∈ allP A, Long L p ∨ Deep m L p
  · obtain ⟨p,i,n⟩ := g
    obtain ⟨b,c⟩ := quiet (n.elim (quietLong f x i) (quietDeep a hm f x i))
    have := tailSum a hm f.ll (f.aa x) (.inl rfl) (f.al x Subset.rfl) (aLongLimit a hm f x)
      (by rw [(f.aa x).count];decide)
    omega
  have tail : (∑ p ∈ allP A, tailFee m L p) = 0 := by
    apply sum_eq_zero
    intro p i
    have n : ¬ Long L p ∧ ¬ Deep m L p := not_or.mp fun e => g ⟨p,i,e⟩
    simp [tailFee,fee,n]
  omega

def bill (m : ℕ) (L : Fam α) (C E : Finset (Fam α)) (A : Fam α) (p : Finset α) :=
  costA m L C E p + fee (mate C A p) 75

theorem budgetA (a : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E) (x : A ∈ C) :
    ∑ p ∈ allP A, bill m L C E A p ≤ 450 := by
  unfold bill
  rw [sum_add_distrib,sumFee]
  exact (Nat.lt_or_ge (cnt (allP A) (active L E)) 2).elim
    (fun l => littleA a hm f x (by omega)) (manyA a hm f x)

end
end BES.Ten
end
