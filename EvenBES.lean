module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
@[expose] public section
open Finset
namespace BES
variable {α : Type} [DecidableEq α]
abbrev Fam (α : Type) := Finset (Finset α)
def V (S : Fam α) := S.biUnion id
def Triple (H : Fam α) := ∀ e ∈ H, e.card = 3
def Tight (S : Fam α) := S.Nonempty ∧ (V S).card = S.card + 2
def Adm (k : ℕ) (H : Fam α) := Triple H ∧ ∀ S ⊆ H, S.Nonempty → S.card ≤ k →
  S.card + 2 ≤ (V S).card ∧ (S.card = k → S.card + 3 ≤ (V S).card)
def Witness (H : Fam α) (p : Finset α) (j : ℕ) :=
  p.card = 2 ∧ ∃ S ⊆ H, Tight S ∧ S.card = j ∧ p ⊆ V S
variable {H S T B : Fam α} {k : ℕ}
lemma monoV (h : S ⊆ T) : V S ⊆ V T := biUnion_subset_biUnion_of_subset_left id h
lemma counts (S T : Fam α) :
    (V (S ∪ T)).card + (V S ∩ V T).card = (V S).card + (V T).card := by
  unfold V
  rw [union_biUnion, card_union_add_card_inter]
lemma glue (a : Adm k H) (hs : S ⊆ H) (ht : T ⊆ H)
    (s : Tight S) (t : Tight T) (dis : Disjoint S T)
    (size : S.card + T.card ≤ k) (meet : 2 ≤ (V S ∩ V T).card) :
    Tight (S ∪ T) ∧ S.card + T.card < k ∧ (V S ∩ V T).card = 2 := by
  have u : (S ∪ T).Nonempty := s.1.mono subset_union_left
  have c := card_union_of_disjoint dis
  obtain ⟨lo,hi⟩ := a.2 _ (union_subset hs ht) u (by omega)
  have e := counts S T
  have es := s.2
  have et := t.2
  exact ⟨⟨u, by omega⟩, by omega, by omega⟩
lemma uncross (a : Adm k H) (hs : S ⊆ H) (ht : T ⊆ H)
    (s : Tight S) (t : Tight T) (i : (S ∩ T).Nonempty) (size : (S ∪ T).card ≤ k) :
    Tight (S ∩ T) ∧ Tight (S ∪ T) ∧ V (S ∩ T) = V S ∩ V T ∧ (S ∪ T).card < k := by
  have u : (S ∪ T).Nonempty := s.1.mono subset_union_left
  have m : V (S ∩ T) ⊆ V S ∩ V T :=
    subset_inter (monoV inter_subset_left) (monoV inter_subset_right)
  have cm := card_le_card m
  have c := card_union_add_card_inter S T
  have e := counts S T
  have es := s.2
  have et := t.2
  obtain ⟨lo,hi⟩ := a.2 _ (union_subset hs ht) u size
  have ci := card_le_card (show S ∩ T ⊆ S ∪ T from inter_subset_left.trans subset_union_left)
  have li := (a.2 _ (inter_subset_left.trans hs) i (by omega)).1
  exact ⟨⟨i, by omega⟩, ⟨u, by omega⟩, eq_of_subset_of_card_le m (by omega), by omega⟩

-- Claim 9.2 and the external witness rule of Sections 6 and 11.
lemma separate (a : Adm k H) (hb : B ⊆ H) (hs : S ⊆ H) (ht : T ⊆ H)
    (b : Tight B) (s : Tight S) (t : Tight T) (ds : Disjoint B S) (dt : Disjoint B T)
    (size : B.card + S.card + T.card ≤ k)
    {p q : Finset α} (hp : p.card = 2) (hq : q.card = 2) (ne : p ≠ q)
    (ps : p ⊆ V S) (pb : p ⊆ V B) (qt : q ⊆ V T) (qb : q ⊆ V B) :
    Disjoint S T := by
  by_contra bad
  have i := not_disjoint_iff_nonempty_inter.mp bad
  have bound := card_union_le S T
  have st := (uncross a hs ht s t i (by omega)).2.1
  have m : p ⊆ V B ∩ V (S ∪ T) := subset_inter pb (ps.trans (monoV subset_union_left))
  have n : q ⊆ V B ∩ V (S ∪ T) := subset_inter qb (qt.trans (monoV subset_union_right))
  have cm := card_le_card m
  have eq := (glue a hb (union_subset hs ht) b st (disjoint_union_right.mpr ⟨ds,dt⟩)
    (by omega) (by omega)).2.2
  exact ne ((eq_of_subset_of_card_le m (by omega)).trans
    (eq_of_subset_of_card_le n (by omega)).symm)

theorem count51 (e q p₁ p₂ p u lA lB : ℕ)
    (h : 8*e + u ≤ 3*q + lA + lB) (hu : u + p₁ = q)
    (ha : lA + p₁ ≤ p) (hb : lB + p₂ ≤ p) (hq : q ≤ p₂) :
    8*e + (p - p₂) ≤ 3*p := by omega

-- Equation (5), d=12, c=3, alpha=1/5, L=22. Twice the binomial.
theorem capacity94 (a : ℕ) (ha : 1 ≤ a) :
    let h := (a+1)/2
    360*a + 186 ≤ 4*((12*h+2)*(12*h+1) + (if a = 2 then 48 else 0)) := by
  dsimp
  split
  · subst a; decide
  · by_cases small : a = 1
    · subst a; decide
    have h : 2 ≤ (a+1)/2 := by omega
    have m := Nat.mul_le_mul_right (12*((a+1)/2)+1) (show 26 ≤ 12*((a+1)/2)+2 by omega)
    omega

-- Weighted local case with multiple 3-marks, Section 11. Scale by 6*(2D+1).
theorem multi11 (x y s t u z r D : ℕ) (hd : D ≥ 4)
    (cap : x+y+z ≤ 4) (one : y+t+s ≤ 1) (pool : u+r+x+y+s ≤ 15) (link : z ≤ r) :
    3*(2*D-2)*(z+t) + 2*(2*D+1)*x + 6*(2*D+1)*(y+s) + 6*u ≤ 18*(2*D+1)+24 := by
  have h := Nat.mul_le_mul_left (6*D-12) (show z+x ≤ 4 by omega)
  have i := Nat.mul_le_mul_left (12*D) one
  have j := Nat.mul_le_mul_right x (show 4*D+2 ≤ 6*D-6 by omega)
  have l := Nat.mul_le_mul_right t (show 3*(2*D-2) ≤ 12*D by omega)
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.sub_mul] at *
  omega

-- Rows indexed from zero, including a zero sentinel at column zero.
def n2 (l : ℕ) := 2*l*(l-1)
def n1 (j l : ℕ) := 2*l*(2*j+1-2*l)
def M (j : ℕ) := 2*j*j+1-j
def n0 (j l : ℕ) := M j - n1 j l - n2 l
def incoming (j : ℕ) (row : List ℕ) (m : ℕ) :=
  n0 j (m-1)*row[m-1]?.getD 0 + n1 j m*row[m]?.getD 0 + n2 (m+1)*row[m+1]?.getD 0
def rows : ℕ → List ℕ
  | 0 => []
  | 1 => [0,1]
  | j+2 =>
    let prev := rows (j+1)
    0 :: (List.range (j+2)).map fun i => incoming (j+1) prev (i+1) / (i+1)
def checkStep (j : ℕ) : Bool :=
  let old := rows j
  let newRow := rows (j+1)
  (List.range j).all (fun i => old[i+1]?.getD 0 == 0 ||
    n1 j (i+1) + n2 (i+1) ≤ M j) &&
  (List.range (j+1)).all fun i =>
    (i+1)*newRow[i+1]?.getD 0 == incoming j old (i+1)
def column (r : ℕ) := (List.range r).map fun i => (rows (i+1))[1]?.getD 0
set_option maxHeartbeats 5000000 in
theorem exactSteps : ((List.range 8).all fun i => checkStep (i+1)) = true := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem firstNine : column 9 = [1,2,12,124,1904,39672,1056688,34522640,1342530816] := by
  decide +kernel
theorem totals : (column 9).sum = 1378151859 ∧ ((column 9).take 6).sum = 41715 ∧
    ((column 9).take 3).sum = 15 := by
  rw [firstNine]
  decide

#print axioms monoV
#print axioms counts
#print axioms glue
#print axioms uncross
#print axioms separate
#print axioms count51
#print axioms capacity94
#print axioms multi11
#print axioms exactSteps
#print axioms firstNine
#print axioms totals
end BES

namespace BES
theorem multi8 (x y s t u z r : ℕ) (cap : x+y+z ≤ 4)
    (one : y+t+s ≤ 1) (pool : u+r+x+y+s ≤ 15) (link : z ≤ r) :
    14*(z+t)+10*x+31*(y+s)+u ≤ 97 ∧
    (y+t+s = 0 → 14*(z+t)+10*x+31*(y+s)+u ≤ 67) := by omega

-- The next piece must be disjoint from the full prefix.
variable {α : Type} [DecidableEq α]
def Steps (H S : Fam α) : List (Fam α) → Prop
  | [] => True
  | T :: ts => T ⊆ H ∧ Tight T ∧ Disjoint S T ∧ 2 ≤ (V S ∩ V T).card ∧
      Steps H (S ∪ T) ts
def Exact (S : Fam α) : List (Fam α) → Prop
  | [] => True
  | T :: ts => (V S ∩ V T).card = 2 ∧ Exact (S ∪ T) ts
theorem chain {k : ℕ} {H S : Fam α} (a : Adm k H) (hs : S ⊆ H) (s : Tight S)
    (ts : List (Fam α)) (h : Steps H S ts) (size : S.card + (ts.map card).sum ≤ k) :
    S.card + (ts.map card).sum < k ∧ Exact S ts ∧
    Tight (ts.foldl (· ∪ ·) S) ∧ (ts.foldl (· ∪ ·) S).card = S.card + (ts.map card).sum := by
  induction ts generalizing S with
  | nil =>
    simp only [List.map_nil,List.sum_nil,Nat.add_zero,List.foldl_nil,Exact] at *
    have p := (a.2 _ hs s.1 size).2
    have eq := s.2
    exact ⟨by omega,trivial,s,trivial⟩
  | cons T ts ih =>
    simp only [List.map_cons,List.sum_cons,List.foldl_cons,Steps,Exact] at *
    obtain ⟨ht,t,d,m,rest⟩ := h
    obtain ⟨st,_,e⟩ := glue a hs ht s t d (by omega) m
    have c := card_union_of_disjoint d
    obtain ⟨lt,ex,f,g⟩ := ih (union_subset hs ht) st rest (by omega)
    exact ⟨by omega,⟨e,ex⟩,f,by omega⟩
#print axioms multi8
#print axioms chain
end BES

-- Uniform version of Lemma 8.2, conditional on the two branch counts.
theorem BES.short82 (j a p : ℕ) (shadow : 2*j+a ≤ p) (forest : 3*j+1 ≤ p+a) :
    5*j+1 ≤ 2*p ∧ (j=4 → 11 ≤ p) ∧ (j=6 → 16 ≤ p) := by omega
#print axioms BES.short82
