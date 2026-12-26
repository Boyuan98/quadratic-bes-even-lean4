module
public import RevisionReturnI
public import RevisionReturnB
@[expose] public section
/-!
The 450-unit budget. Use the local exclusions on additional pairs.
The only large-system obstruction is a 24-set inside a 36-set.
-/
namespace BES.Revision.Return
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine Ten
open BES.Revision.Blocks
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y H M P L : Fam α}
  {p q r : Finset α} {i j n m b : ℕ} {C E : Finset (Fam α)}
  {l v : Finset α → Prop} {w : Finset α → ℕ}

def gapOnly (L : Fam α) (p : Finset α) := RowOne.anchored L (mark L p)

lemma gapOfLive (y : live L E (gapOnly L) p) : Gap L p := ⟨y.1.2,y.2⟩

lemma noTiny (A L : Fam α) (E : Finset (Fam α)) :
    cnt (allP A) (tiny L E (gapOnly L) (fun _ => True)) = 0 := cntZero fun _ _ z => z.2 trivial

lemma noStarII (a : Condition m G) (hm : 2 ≤ m) (f : Frame G M L C E) (x : A ∈ C)
    (i : cnt (allP A) (partialPay C E) = 4)
    (s : cnt (allP A) (single L E) = 1) :
    cnt (allP A) (extended L E (gapOnly L)) = 0 := by
  obtain ⟨p,u,t⟩ := cntPos (show 0 < cnt (allP A) (partialPay C E) by omega)
  obtain ⟨r,k,j⟩ := cntPos (show 0 < cnt (allP A) (single L E) by omega)
  have many : 3 ≤ cnt (allP A) (inside E) :=
    (show 3 ≤ cnt (allP A) (partialPay C E) by omega).trans (cntMono fun _ _ b => b.1.1.1)
  apply cntZero
  rintro q y ⟨g,W,b,d⟩
  have ne : q ≠ r := by
    rintro rfl
    exact freeShadow f.clean g.1.2.1 g.1.2.2 (.inl rfl) j.2
  exact threeContacts a hm f x many u t.2 y (b.wit (allMono d (lock g.1.2.2))) k
    ((shOne f.clean.a).mp j.2) ne

set_option maxHeartbeats 1400000

lemma contactII (f : Frame G M L C E) (x : A ∈ C) (d : Rules L C E l v w) (u : p ∈ allP A) :
    let j₀ := gapOnly L
    let r₀ : Finset α → Prop := fun _ => True
    aFee C E w p ≤ fee (single L E p) 150 + fee (full C E p) 150 + fee (partialPay C E p) 50 +
      fee (kept L C E j₀ r₀ p) 75 + fee (sent L C E j₀ r₀ p) 75 +
      fee (extended L E j₀ p) 150 + fee (l p) 30 + fee (v p) 3 := by
  dsimp only
  by_cases y : inside E p
  · rw [aFee,ite_eq_left y,Ten.share]
    split
    next h =>
      split
      next z =>
        have t : full C E p := ⟨⟨y,h.2⟩,z⟩
        rw [show fee (full C E p) 150 = 150 from ite_eq_left t]
        omega
      next z =>
        have t : partialPay C E p := ⟨⟨⟨y,h.2⟩,z⟩,h.1⟩
        rw [show fee (partialPay C E p) 50 = 50 from ite_eq_left t]
        omega
    exact Nat.zero_le _
  rw [aFee,ite_eq_right y]
  have b := d.bound p
  by_cases n : p ∈ near L
  · have s : single L E p := ⟨y,noTwo f x u n⟩
    rw [show fee (single L E p) 150 = 150 from ite_eq_left s]
    omega
  by_cases g : Gap L p
  · have h : live L E (gapOnly L) p := ⟨⟨y,g.1⟩,g.2⟩
    by_cases e : Ext L (mark L p) 5
    · have t : extended L E (gapOnly L) p := ⟨h,e⟩
      rw [show fee (extended L E (gapOnly L) p) 150 = 150 from ite_eq_left t]
      omega
    have t : one L E (gapOnly L) (fun _ => True) p := ⟨⟨h,e⟩,trivial⟩
    have z := d.split p ⟨⟨A,x,u⟩,y⟩ g e
    rw [splitFees _ _ _ t] at z
    omega
  have := d.tail p n g
  omega

theorem fourBudgetII (a : Condition m G) (hm : 2 ≤ m) (f : Frame G M L C E)
    (x : A ∈ C) (d : Rules L C E l v w) :
    ∑ p ∈ allP A, aTotal C E w A p ≤ 450 := by
  have sums := sum_le_sum (s:=allP A) fun _ u => contactII f x d u
  simp only [sum_add_distrib,sumFee] at sums
  have h := restrictions (x₀:=partialPay C E) (v:=v) f x (gapOnly L) (fun _ => True)
    (fun _ t => t.1) d.longs
    (fun p i b => ⟨(d.four A x p i b).2,fun q u s => ((d.four A x p i b).1 q u).2.1 (gapOfLive s)⟩)
  rw [noTiny] at h
  have lc : cnt (allP A) l ≤ 5 :=
    (cntMono fun p _ y => bothOfLong (d.longs p y)).trans (fourBlock a hm f x)
  have vc : cnt (allP A) v ≤ 15 :=
    le_trans (cntBound (Z:=allP A) (fun _ u _ => u)) (le_of_eq (f.aa x).count)
  have exc : 1 ≤ cnt (allP A) v → cnt (allP A) l = 0 := by
    intro z
    obtain ⟨p,i,b⟩ := cntPos z
    exact cntZero fun q u => ((d.four A x p i b).1 q u).2.2
  have k := Cost.fourII h lc vc exc (noStarII a hm f x)
  unfold aTotal
  rw [sum_add_distrib,sumFee]
  omega

/-- Row II of Lemma 8.3 for arbitrary integer weights that satisfy
    the stated local bounds. No lower bound on their mass is assumed. -/
theorem lemma83II (a : Condition m G) (hm : 2 ≤ m) (f : Frame G M L C E)
    (d : Rules L C E l v w) :
    (∑ p ∈ allP L, w p) + 450*(4*C.card+6*E.card) ≤
      ∑ p ∈ allP G, update C E w p := by
  have u : ∀ A ∈ C, A ⊆ G := fun _ h => (f.aa h).sub
  have r : ∀ B ∈ E, B ⊆ G := fun _ h => (f.six.block _ h).sub
  have z := sum_le_sum (s:=allP G) (fun p _ => balance (w:=w) f p)
  simp only [sum_add_distrib,← mul_sum] at z
  rw [transposeCard u (i:=15) (fun _ x => (f.aa x).count),
    transposeCard r (i:=28) (fun _ y => (f.six.block _ y).count),
    transposeCost u (aTotal C E w),transposeCost r (fun _ => bTotal C E w)] at z
  have inc := sum_le_sum_of_subset (f:=w) (allMono f.ll)
  have ca := sum_le_sum (s:=C) fun _ h => fourBudgetII a hm f h d
  have cb := sum_le_sum (s:=E) fun _ h => sixBudget a hm f h d
  rw [sum_const,smul_eq_mul] at ca cb
  omega

end
end BES.Revision.Return
end
