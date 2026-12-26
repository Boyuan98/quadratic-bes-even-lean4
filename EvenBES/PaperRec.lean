module
public import PaperValue
@[expose] public section
namespace BES.Rec
open Finset
open scoped Classical
noncomputable section
variable {n m j k r : ℕ}

/-- Integer coefficients as printed in §4.1, with genuine subtraction. -/
def twoZ (l : ℕ) : ℤ := 4*(l.choose 2 : ℤ)
def oneZ (j l : ℕ) : ℤ := 2*(l:ℤ)*(2*j+1-2*l)
def zeroZ (j l : ℕ) : ℤ := 2*(j:ℤ)*j-j+1 - oneZ j l - twoZ l
def coeffZ (j l i : ℕ) : ℤ :=
  if i = 0 then zeroZ j l else if i = 1 then oneZ j l else twoZ l

/-- The index condition m = l+1-i is expressed without subtraction. -/
def weighted (F : ℕ → ℕ → ℕ) (j m : ℕ) : ℤ :=
  ∑ l ∈ Icc 1 j, ∑ i ∈ range 3,
    if m+i=l+1 then coeffZ j l i * F j l else 0

structure Recurrence41 (F : ℕ → ℕ → ℕ) : Prop where
  empty : ∀ l, F 0 l = 0
  sentinel : ∀ j, F j 0 = 0
  first : ∀ l, F 1 l = if l=1 then 1 else 0
  step : ∀ j, 1 ≤ j → ∀ m : ℕ, 1 ≤ m → (m:ℤ) * F (j+1) m = weighted F j m

lemma zeroSlot (j : ℕ) : f j 0 = 0 := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [← Tree.countF (by omega),Tree.noZero Tree.Good.nil (by simp)]

lemma noOutside (hj : 1 ≤ j) (l : ℕ) (h : l ∉ Icc 1 j) : f j l = 0 := by
  rw [mem_Icc] at h
  by_cases u : l = 0
  · rw [u,zeroSlot]
  rw [← Tree.countF hj,Tree.tooHigh _ (by omega)]

lemma reachable (hj : 1 ≤ j) {l : ℕ} (h : f j l ≠ 0) :
    1 ≤ l ∧ l ≤ j ∧ n0 j l + n1 j l + n2 l = M j := by
  obtain ⟨u,v⟩ := mem_Icc.mp (show l ∈ Icc 1 j from by
    by_contra n;exact h (noOutside hj l n))
  refine ⟨u,v,?_⟩
  rw [← Tree.countF hj,Tree.N] at h
  obtain ⟨I,m⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨a,e⟩ := mem_filter.mp m
  obtain ⟨⟨g,c⟩,_⟩ := Tree.abv.mp a
  obtain ⟨x,y,z⟩ := Tree.degrees g
    (show Tree.live ∅ I ⊆ Tree.leaves I from sdiff_subset)
  rw [← c,← e,← x,← y,← z]
  simpa [g.num] using (Tree.classify I (Tree.live ∅ I) (fun _ => 1)).symm

theorem allSteps (hj : 1 ≤ j) : checkStep j = true := by
  simp only [checkStep,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,
    beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro i _
    change f j (i+1) = 0 ∨ _
    by_cases h : f j (i+1) = 0
    · exact .inl h
    exact .inr (by have := (reachable hj h).2.2;omega)
  exact fun i _ => exactIncoming hj (show 1 ≤ i+1 by omega)

lemma castTwo (l : ℕ) : twoZ l = (n2 l:ℤ) := by
  have h : l.choose 2 * 2 = l*(l-1) := by
    induction l with
    | zero => decide
    | succ l ih =>
      rw [Nat.choose_succ_succ',Nat.choose_one_right,add_mul,ih,Nat.succ_sub_one]
      cases l with
      | zero => decide
      | succ l => rw [Nat.succ_sub_one];ring
  unfold twoZ n2
  exact_mod_cast (by linarith : 4*l.choose 2 = 2*l*(l-1))

lemma castCoeffs (hj : 1 ≤ j) {l : ℕ} (h : f j l ≠ 0) :
    zeroZ j l = (n0 j l:ℤ) ∧ oneZ j l = (n1 j l:ℤ) := by
  obtain ⟨_,v,z⟩ := reachable hj h
  have y : oneZ j l = (n1 j l:ℤ) := by
    unfold oneZ n1
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 2*l ≤ 2*j+1)]
    push_cast
    rfl
  refine ⟨?_,y⟩
  rw [zeroZ,y,castTwo]
  have eq : n0 j l + n1 j l + n2 l + j = 2*j*j+1 := z ▸ Nat.sub_add_cancel (Tree.mpos _)
  zify at eq
  linarith

lemma weighted_eq (hj : 1 ≤ j) (m : ℕ) :
    weighted f j (m+1) = (incoming j (rows j) (m+1) : ℤ) := by
  have pick (u : ℕ) (a : ℕ → ℤ) :
      (∑ l ∈ Icc 1 j, if u=l then a l * f j l else 0) = a u * f j u := by
    rw [sum_ite_eq]
    split
    · rfl
    next h => simp [noOutside hj u h]
  have eq (l : ℕ) :
      (∑ i ∈ range 3, if m+1+i=l+1 then coeffZ j l i * f j l else 0) =
      (if m=l then (n0 j l:ℤ) * f j l else 0) +
      (if m+1=l then (n1 j l:ℤ) * f j l else 0) +
      (if m+2=l then (n2 l:ℤ) * f j l else 0) := by
    by_cases t : f j l = 0
    · simp [t]
    obtain ⟨x,y⟩ := castCoeffs hj t
    simp [sum_range_succ,coeffZ,x,y,castTwo,show m+1+2=m+2+1 by omega]
  unfold weighted
  rw [sum_congr rfl (fun l _ => eq l),sum_add_distrib,sum_add_distrib,
    pick m (fun l => n0 j l),pick (m+1) (fun l => n1 j l),pick (m+2) (fun l => n2 l)]
  simp [incoming,f]

theorem satisfies : Recurrence41 f := by
  refine ⟨fun _ => by simp [f,rows],zeroSlot,?_,?_⟩
  · rintro (_|_|l)
    · rfl
    · rfl
    simp [f,rows]
  intro j hj m hm
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [weighted_eq hj]
  exact_mod_cast exactIncoming hj hm

theorem unique {F : ℕ → ℕ → ℕ} (a : Recurrence41 F) : F = f := by
  funext j
  induction j with
  | zero => exact funext fun l => (a.empty l).trans (satisfies.empty l).symm
  | succ j ih =>
    funext m
    by_cases v : j = 0
    · subst j
      exact (a.first m).trans (satisfies.first m).symm
    by_cases t : m = 0
    · subst m
      exact (a.sentinel _).trans (zeroSlot _).symm
    have e : weighted F j m = weighted f j m := by unfold weighted;rw [ih]
    have y := (a.step j (by omega) m (by omega)).trans
      (e.trans (satisfies.step j (by omega) m (by omega)).symm)
    exact_mod_cast mul_left_cancel₀ (by exact_mod_cast t : (m:ℤ) ≠ 0) y

theorem existsUnique : ∃! F, Recurrence41 F := ⟨f,satisfies,fun _ => unique⟩

#print axioms allSteps
#print axioms existsUnique

end
end BES.Rec
end
