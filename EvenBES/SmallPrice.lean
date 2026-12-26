module
public import SmallShadow
@[expose] public section
namespace BES.Small
open Finset Block Incidence GlobalCount
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α] {k n t i j : ℕ}
  {G B C D E A S T X Y R W : Fam α} {e f g p q z : Finset α}
  {I J : Finset (Fam α)}

/-- Integer units for the two small even cases. -/
def unit (k : ℕ) := if k = 6 then 61 else 7
def low (k : ℕ) := if k = 6 then 55 else 6
def cost (k : ℕ) := if k = 6 then 165 else 18
def bonus (k : ℕ) := if k = 6 then 18 else 3

def due (k : ℕ) (G D : Fam α) :=
  if Extends G D then (if k = 6 ∧ ¬ Tall G D then 36 else unit k)
  else if k = 6 then 25 else 1

def front (k : ℕ) (G : Fam α) (q : Finset α) :=
  if Bright G q then unit k else low k

def assign (k : ℕ) (G : Fam α) (q : Finset α) :=
  if q ∈ shadow G then front k G q else ∑ D ∈ fiber G q, due k G D

def spare (k : ℕ) (G : Fam α) (q : Finset α) := unit k - assign k G q

lemma dueMax (k : ℕ) (G D : Fam α) : due k G D ≤ unit k := by
  unfold due unit
  split_ifs <;> omega

lemma fiberCost6 (a : Adm 6 G) (q : Finset α) :
    (∑ D ∈ fiber G q, due 6 G D) ≤ 61 := by
  have l := fiberBound a (.inr rfl) q
  by_cases b : (fiber G q).card ≤ 1
  · have v := sum_le_sum (s:=fiber G q) (fun D _ => dueMax 6 G D)
    rw [sum_const,smul_eq_mul,show unit 6 = 61 by rfl] at v
    omega
  obtain ⟨D,E,n,c⟩ := card_eq_two.mp (show (fiber G q).card = 2 by omega)
  have d : D ∈ fiber G q := by rw [c];simp
  have e : E ∈ fiber G q := by rw [c];simp
  have t : ¬ Tall G D := fun y => n (tallUnique a d y e)
  have u : ¬ Tall G E := fun y => n (tallUnique a e y d).symm
  have y : ¬ (Extends G D ∧ Extends G E) :=
    fun r => n (extendsUnique a d r.1 e r.2)
  rw [c,sum_pair n]
  simp only [due,t,u,not_false_eq_true,and_self,↓reduceIte]
  split_ifs <;> first | decide | exact (y ⟨by assumption,by assumption⟩).elim

lemma assignLe (a : Adm k G) (hk : k = 4 ∨ k = 6) (q : Finset α) :
    assign k G q ≤ unit k := by
  unfold assign
  split
  · unfold front unit low
    split_ifs <;> omega
  rcases hk with rfl|rfl
  · have l := fiberBound a (.inl rfl) q
    have v := sum_le_sum (s:=fiber G q) (fun D _ => dueMax 4 G D)
    rw [sum_const,smul_eq_mul] at v
    unfold unit at *
    norm_num at *
    omega
  exact fiberCost6 a q

lemma Host.spare11 (h : Host G D e) (a : Adm 6 G)
    (m : q ∈ holes (bunch D e)) (v : q ∉ shadow G) : 11 ≤ spare 6 G q := by
  have l := fiberBound a (.inr rfl) q
  have y : ∀ E ∈ fiber G q, due 6 G E = 25 := by
    intro E u
    simp [due,h.noThird a m u]
  rw [spare,assign,ite_eq_right v,sum_congr rfl y,sum_const,smul_eq_mul]
  rw [show unit 6 = 61 by rfl]
  omega

lemma Host.spare61 (h : Host G D e) (a : Adm 6 G)
    (u : OpenGap G (bunch D e)) : 61 ≤ ∑ q ∈ holes (bunch D e), spare 6 G q := by
  obtain ⟨q,m,o,W,s,t,c,b⟩ := u
  have w : spare 6 G q = 61 := by
    rw [spare,assign,ite_eq_right o,h.noSecond a m s t c b,sum_empty,Nat.sub_zero]
    rfl
  exact w.ge.trans (single_le_sum (f:=spare 6 G) (fun _ _ => Nat.zero_le _) m)

lemma Host.spare12 (h : Host G D e) (a : Adm 6 G) (c : Closed G (bunch D e)) :
    12 ≤ ∑ q ∈ holes (bunch D e), spare 6 G q := by
  by_cases u : OpenGap G (bunch D e)
  · exact (by decide : 12 ≤ 61).trans (h.spare61 a u)
  have z : ∀ q ∈ holes (bunch D e), 6 ≤ spare 6 G q := by
    intro q m
    by_cases v : q ∈ shadow G
    · have no : ¬ Bright G q := fun b => u (h.openBright a c m b)
      rw [spare,assign,ite_eq_left v,front,ite_eq_right no]
      decide
    exact (by decide : 6 ≤ 11).trans (h.spare11 a m v)
  have y := sum_le_sum z
  rw [sum_const,smul_eq_mul,h.gapCount a (by decide)] at y
  exact y

lemma Host.spare22 (h : Host G D e) (a : Adm 6 G) (c : Closed G (bunch D e))
    (v : Host G E e) (ne : D ≠ E) :
    22 ≤ ∑ q ∈ holes (bunch D e), spare 6 G q := by
  have y := sum_le_sum (s:=holes (bunch D e))
    (fun _ m => h.spare11 a m (h.second a c v ne m))
  rw [sum_const,smul_eq_mul,h.gapCount a (by decide)] at y
  exact y

end
end BES.Small
end
