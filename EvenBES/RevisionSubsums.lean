module
public import RevisionRestore
@[expose] public section
/-!
The common subsum argument in Sections 6 and 9. The result for d = 12
improves L = 22 to 11. The family of witnesses is chosen once, so the
selected pairs are distinct even if a pair has several possible sizes.
-/
namespace BES.Revision.Subsums
open Finset External Nine
open scoped Classical
noncomputable section

section Arithmetic
variable {ι : Type} [DecidableEq ι] {I J : Finset ι} {f : ι → ℕ} {k j r : ℕ}

def Avoids (I : Finset ι) (f : ι → ℕ) (k : ℕ) :=
  ∀ T ⊆ I, ∑ i ∈ T, f i ≠ k

def Full (I : Finset ι) (f : ι → ℕ) :=
  ∀ n ≤ ∑ i ∈ I, f i, ∃ T ⊆ I, ∑ i ∈ T, f i = n

omit [DecidableEq ι] in
lemma singleSize (no : Avoids I f k) (eq : r*j = k) :
    (I.filter (fun i => f i = j)).card < r := by
  by_contra! many
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq many
  apply no T (sub.trans (filter_subset _ _))
  rw [sum_congr rfl (show ∀ i ∈ T, f i = j from fun i h => (mem_filter.mp (sub h)).2),
    sum_const,sz,smul_eq_mul,eq]

omit [DecidableEq ι] in
lemma completeOnes (one : ∀ i ∈ I, f i = 1) : Full I f := by
  intro n hn
  rw [sum_congr rfl one,sum_const,smul_eq_mul,mul_one] at hn
  obtain ⟨T,s,e⟩ := exists_subset_card_eq hn
  refine ⟨T,s,?_⟩
  rw [sum_congr rfl (show ∀ i ∈ T, f i = 1 from fun i h => one i (s h)),
    sum_const,smul_eq_mul,mul_one,e]

lemma appendOne (full : Full I f) (x : ι) (out : x ∉ I)
    (lim : f x ≤ (∑ i ∈ I, f i)+1) : Full (insert x I) f := by
  intro n hn
  rw [sum_insert out] at hn
  by_cases small : n ≤ ∑ i ∈ I, f i
  · obtain ⟨T,s,e⟩ := full n small
    exact ⟨T,s.trans (subset_insert _ _),e⟩
  obtain ⟨T,s,e⟩ := full (n-f x) (by omega)
  refine ⟨insert x T,insert_subset_insert x s,?_⟩
  rw [sum_insert (mt (@s x) out),e]
  omega

lemma enlarge (full : Full I f) (sub : I ⊆ J)
    (lim : ∀ i ∈ J, f i ≤ (∑ x ∈ I, f x)+1) : Full J f := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases eq : J = I
    · rwa [eq]
    obtain ⟨x,hx,out⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm eq⟩)
    have s : I ⊆ J.erase x := subset_erase.mpr ⟨sub,out⟩
    have r := ih _ (erase_ssubset hx) s (fun i h => lim i (mem_of_mem_erase h))
    have y := sum_le_sum_of_subset s (f := f)
    have z := appendOne r x (notMem_erase _ _) ((lim x hx).trans (by omega))
    rwa [insert_erase hx] at z

omit [DecidableEq ι] in
lemma total (pos : ∀ i ∈ I, 1 ≤ f i) : I.card ≤ ∑ i ∈ I, f i := by
  simpa only [sum_const,smul_eq_mul,mul_one] using sum_le_sum pos

theorem five (valid : ∀ i ∈ I, 1 ≤ f i ∧ f i ≤ 3) (no : Avoids I f 6) :
    I.card ≤ 5 := by
  by_contra! many
  have c2 := singleSize no (show 3*2 = 6 by rfl)
  have c3 := singleSize no (show 2*3 = 6 by rfl)
  let S := I.filter fun i => f i = 1
  have cover : I ⊆ S ∪ I.filter (fun i => f i = 2) ∪ I.filter (fun i => f i = 3) := by
    intro i h
    simp only [S,mem_union,mem_filter,h,true_and]
    have := valid i h
    omega
  have nc := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have n : 3 ≤ S.card := by omega
  have p : ∀ i ∈ S, f i = 1 := fun _ h => (mem_filter.mp h).2
  have w := n.trans (total (f:=f) (fun i h => (p i h).ge))
  have all := enlarge (completeOnes p) (show S ⊆ I from filter_subset _ _)
    (fun i h => by have := valid i h; omega)
  obtain ⟨T,s,e⟩ := all 6 ((Nat.succ_le_of_lt many).trans (total fun i h => (valid i h).1))
  exact no T s e

theorem eleven (valid : ∀ i ∈ I, (1 ≤ f i ∧ f i ≤ 4) ∨ f i = 6)
    (no : Avoids I f 12) : I.card ≤ 11 := by
  have c4 := singleSize no (show 3*4 = 12 by rfl)
  have c6 := singleSize no (show 2*6 = 12 by rfl)
  let J := I.filter fun i => f i ≤ 3
  have cover : I ⊆ J ∪ I.filter (fun i => f i = 4) ∪ I.filter (fun i => f i = 6) := by
    intro i h
    simp only [J,mem_union,mem_filter,h,true_and]
    have := valid i h
    omega
  have nc := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have pos : ∀ i ∈ I, 1 ≤ f i := fun i h => by have := valid i h;omega
  by_cases six : ∃ i ∈ I, f i = 6
  · obtain ⟨x,hx,e⟩ := six
    have small : Avoids J f 6 := by
      intro T s eq
      have out : x ∉ T := fun h => (show f x ≤ 3 from (mem_filter.mp (s h)).2).not_gt (by omega)
      apply no (insert x T) (insert_subset hx (s.trans (filter_subset _ _)))
      rw [sum_insert out,e,eq]
    have b := five (I:=J) (fun i h => ⟨pos i (mem_filter.mp h).1,(mem_filter.mp h).2⟩) small
    omega
  push Not at six
  have zero : (I.filter (fun i => f i = 6)).card = 0 :=
    card_eq_zero.mpr (filter_eq_empty_iff.mpr six)
  have c2 := singleSize no (show 6*2 = 12 by rfl)
  have c3 := singleSize no (show 4*3 = 12 by rfl)
  by_contra! many
  let S := I.filter fun i => f i = 1
  have cover' : J ⊆ S ∪ I.filter (fun i => f i = 2) ∪ I.filter (fun i => f i = 3) := by
    intro i h
    obtain ⟨u,v⟩ := mem_filter.mp h
    simp only [S,mem_union,mem_filter,u,true_and]
    have := pos i u
    omega
  have nc' := (card_le_card cover').trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have p : ∀ i ∈ S, f i = 1 := fun _ h => (mem_filter.mp h).2
  have ps : 2 ≤ ∑ i ∈ S, f i := (show 2 ≤ S.card by omega).trans
    (total fun i h => (p i h).ge)
  have sj : S ⊆ J := fun i h => mem_filter.mpr ⟨(mem_filter.mp h).1,(p i h).trans_le (by decide)⟩
  have all := enlarge (completeOnes p) sj
    (fun i h => by have : f i ≤ 3 := (mem_filter.mp h).2; omega)
  have pj : 3 ≤ ∑ i ∈ J, f i := (show 3 ≤ J.card by omega).trans
    (total fun i h => pos i (mem_filter.mp h).1)
  have entire := enlarge all (show J ⊆ I from filter_subset _ _)
    (fun i h => by have := valid i h; have := six i h; omega)
  obtain ⟨T,s,e⟩ := entire 12 ((Nat.succ_le_of_lt many).trans (total pos))
  exact no T s e

end Arithmetic

variable {α : Type} [DecidableEq α] {H B G R : Fam α} {k m : ℕ} {c : ℝ}

/-- A sharpened conclusion of Claim 9.2 for the five sizes in Lemma 9.4. -/
theorem localBound (o : Outside k 12 H B R) (I : Fam α)
    (h : ∀ p ∈ I, p ⊆ V B ∧ (Witness R p 1 ∨ Witness R p 2 ∨ Witness R p 3 ∨
      Witness R p 4 ∨ Witness R p 6)) : I.card ≤ 11 := by
  have get : ∀ p ∈ I, ∃ W, OnPair B R p W ∧ ((1 ≤ W.card ∧ W.card ≤ 4) ∨ W.card = 6) := by
    intro p hp
    obtain ⟨inside,w⟩ := h p hp
    rcases w with ⟨pc,W,u,t,e,i⟩|⟨pc,W,u,t,e,i⟩|⟨pc,W,u,t,e,i⟩|⟨pc,W,u,t,e,i⟩|⟨pc,W,u,t,e,i⟩ <;>
      exact ⟨W,⟨pc,inside,u,t,i⟩,by omega⟩
  choose! W good rates using get
  apply eleven (f:=fun p => (W p).card) rates
  intro T sub
  exact claim92 o T W (fun p h => good p (sub h))
    (fun p h => by have := rates p (sub h); omega)

theorem local94 {w : Finset α → ℝ} (t : Thin G w) : Local 12 m G (1/5) 11 w := by
  intro H R B s o n _ _ _
  suffices (bad B R w (1/5)).card ≤ 11 by exact_mod_cast this
  apply localBound o
  intro p u
  refine ⟨(mem_powersetCard.mp (mem_filter.mp u).1).1,?_⟩
  rcases (mem_filter.mp u).2 with y|y
  · by_contra! z
    exact y.not_ge (t p (mt (liftWitness s) z.1) (mt (liftWitness s) z.2.1)
      (mt (liftWitness s) z.2.2.1) (mt (liftWitness s) z.2.2.2.1) (mt (liftWitness s) z.2.2.2.2))
  exact .inl (shWitness (Block.tripleSub o.adm o.rest) y)

theorem input94 (h : LightInput α m c) : Input α 12 m c (1/5) 11 := by
  intro G g
  obtain ⟨w,u,t⟩ := h G g
  exact ⟨w,u,local94 t⟩

theorem values :
    (4/5:ℚ)*(14*13/2-11)-1=63 ∧
    (4/5:ℚ)*(14*13/2+24-11)-1=411/5 ∧
    (4/5:ℚ)*(26*25/2-11)-1=1251/5 ∧
    (411/5:ℚ)-72=51/5 := by norm_num

theorem params94 (hm : 1 ≤ m) (p : 0 < c) (hc : c ≤ 3) : Params 12 m c (1/5) 11 := by
  refine ⟨by decide,hm,p,by norm_num,by norm_num,by norm_num,?_⟩
  apply threeChecks (by decide) p hc le_rfl
  · rw [Check,show capacity 12 1 = 91 by decide];norm_num;linarith
  · rw [Check,show capacity 12 2 = 115 by decide];norm_num;linarith
  · rw [Check,show capacity 12 4 = 325 by decide];norm_num;linarith

theorem finite94 (hm : 2 ≤ m) (p : 0 < c) (hc : c ≤ 3) (h : LightInput α m c)
    (a : Adm (12*m) H) : c*H.card ≤ ((pairs H (12*m)).card:ℝ) :=
  Restore.theorem91Via63 (params94 (by omega) p hc) (input94 h) a

end
end BES.Revision.Subsums
end
