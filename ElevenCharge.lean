module
public import ElevenStar
@[expose] public section
namespace BES.Ten
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}

-- Upper bounds in units of 1/150. Marks on a pair already charged once
-- are never billed twice. On a link, apply the split only on the A side.
def Deep (m : ℕ) (L : Fam α) (p : Finset α) :=
  p ∉ near L ∧ ¬ Witness L p 3 ∧ ¬ Long L p ∧ ∃ i, 7 ≤ i ∧ Tall m L p i
def tailFee (m : ℕ) (L : Fam α) (p : Finset α) :=
  if Long L p then 30 else fee (Deep m L p) 3

lemma tailBound : tailFee m L p ≤ 30 := by unfold tailFee fee;split_ifs <;> omega

lemma deepOdd (a : Residual 12 m G) (hm : 2 ≤ m) (s : L ⊆ G)
    (bA : Box G A b) (l : b = 4 ∨ b = 6) (d : Disjoint A L)
    (u : p ∈ allP A) (z : Deep m L p) (v : q ∈ allP A)
    (k : Witness L q 1 ∨ Witness L q 3 ∨ Long L q) : False := by
  obtain ⟨nn,nt,nl,i,_,t⟩ := z
  have ne : p ≠ q := by
    rintro rfl
    exact k.elim (fun y => nn (nr.mpr (.inl y))) (fun y => y.elim nt nl)
  have y : ∃ j, j%2=1 ∧ j ≤ 5 ∧ Witness L q j := by
    rcases k with w|w|⟨W,g,h,_⟩
    · exact ⟨1,rfl,by decide,w⟩
    · exact ⟨3,rfl,by decide,w⟩
    exact ⟨5,rfl,le_rfl,g.wit (lock h)⟩
  obtain ⟨j,o,h,w⟩ := y
  obtain ⟨T,g,r⟩ := getBox w
  exact tallOther a hm t s bA d u l (liftBox g s) (Disjoint.mono_right g.sub d) o h v r (.inl ne)

lemma quietDeep (a : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E) (x : A ∈ C)
    (u : p ∈ allP A) (z : Deep m L p) : Quiet A L E := by
  rintro q v (y|⟨B,h,y⟩)
  · exact deepOdd a hm f.ll (f.aa x) (.inl rfl) (f.al x Subset.rfl) u z v (.inl y)
  obtain ⟨T,g,r⟩ := getBox y
  obtain ⟨_,_,t⟩ := z.2.2.2
  exact tallOther a hm t f.ll (f.aa x) (f.al x Subset.rfl) u (.inl rfl)
    (liftBox g (f.six.block _ h).sub) (Disjoint.mono_right g.sub (f.ab x h))
    rfl (by decide) v r (.inr (Disjoint.mono_left g.sub (f.bl h Subset.rfl)))

lemma tailSum (a : Residual 12 m G) (hm : 2 ≤ m) (s : L ⊆ G)
    (x : Box G A b) (l : b = 4 ∨ b = 6) (d : Disjoint A L)
    (c : cnt (allP A) (Long L) ≤ n) (h : 3*(allP A).card ≤ 30*n) :
    ∑ p ∈ allP A, tailFee m L p ≤ 30*n := by
  by_cases y : ∃ p ∈ allP A, Deep m L p
  · obtain ⟨p,u,z⟩ := y
    have e := sum_le_sum (s:=allP A) (fun q v => show tailFee m L q ≤ 3 by
      rw [tailFee,ite_eq_right (fun w => deepOdd a hm s x l d u z v (.inr (.inr w)))]
      unfold fee;split <;> omega)
    rw [sum_const,smul_eq_mul,mul_comm] at e
    exact e.trans h
  have e : ∀ p ∈ allP A, tailFee m L p = fee (Long L p) 30 := by
    intro p v
    simp [tailFee,fee,show ¬ Deep m L p from fun z => y ⟨p,v,z⟩]
  rw [sum_congr rfl e,sumFee]
  exact Nat.mul_le_mul_left 30 c

def cap (m : ℕ) (L : Fam α) (C E : Finset (Fam α)) (p : Finset α) : ℕ :=
  if p ∈ near L then 150 else
  if Three L p (mark L p) then
    if Own C E p ∧ ¬ Ext L (mark L p) 5 then
      min 150 (fee (used L C E p) 75 + fee (oddEnd L C E p) 75)
    else 150
  else tailFee m L p
lemma capBound : cap m L C E p ≤ 150 := by
  have := tailBound (m:=m) (L:=L) (p:=p)
  unfold cap
  split_ifs <;> omega
lemma capB : cap m L C E p ≤ fee (p ∈ near L) 150 + fee (Witness L p 3) 150 + tailFee m L p := by
  have h := capBound (m:=m) (L:=L) (C:=C) (E:=E) (p:=p)
  by_cases u : p ∈ near L
  · rw [fee,ite_eq_left u];omega
  by_cases z : Three L p (mark L p)
  · unfold fee;rw [ite_eq_left (z.1.wit (lock z.2))];omega
  rw [cap,ite_eq_right u,ite_eq_right z];omega

def share (C E : Finset (Fam α)) (p : Finset α) : ℕ :=
  if rich C E p ∧ ¬ fast C p then if fast E p then 150 else 50 else 0
def costA (m : ℕ) (L : Fam α) (C E : Finset (Fam α)) (p : Finset α) :=
  if inside E p then share C E p else cap m L C E p
def costB (m : ℕ) (L : Fam α) (C E : Finset (Fam α)) (p : Finset α) :=
  cap m L C E p + fee (inside C p) (150 - share C E p)

end
end BES.Ten
end
