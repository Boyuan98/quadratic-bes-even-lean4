module
public import NineOverlap
@[expose] public section
namespace BES.Nine
open Finset Block Incidence Six LinkCount External
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q : Finset α}
variable {d m i j k n : ℕ} {b u : Pack α} {I E : Finset (Pack α)}
variable {c r l : ℝ}

def capacity (d n : ℕ) := Nat.choose (d*half n + 2) 2 + if n=2 then 2*d else 0
def spare (d : ℕ) (b : Pack α) :=
  if Special d b.a b.B b.X then ∅ else extra b
def zone (d : ℕ) (b : Pack α) := b.area ∪ spare d b

lemma spareShadow : spare d b ⊆ shadow b.B := by
  unfold spare
  split
  · exact empty_subset _
  exact extraShadow
lemma zoneSub (h : Pick d m H b) : zone d b ⊆ allP b.B :=
  union_subset (allMono h.small) (spareShadow.trans shadowP)
lemma zonePairs (h : Pick d m H b) : zone d b ⊆ pairs H (d*m) := by
  intro p y
  obtain ⟨v,c⟩ := mem_powersetCard.mp (zoneSub h y)
  exact memPairs.mpr ⟨_,Nat.mul_le_mul_left _ h.size.le,c,b.B,h.sub,h.top,h.card,v⟩

lemma enough (a : Adm (d*m) H) (h : Pick d m H b) : capacity d b.a ≤ (zone d b).card := by
  have x : b.area.card = Nat.choose (b.X.card+2) 2 := by
    rw [Pack.area,allP,card_powersetCard,h.tight.2]
  have inc := card_le_card (show b.area ⊆ zone d b from subset_union_left)
  by_cases sp : Special d b.a b.B b.X
  · apply le_trans _ inc
    rw [x,sp.2.2.2.2.2.2,sp.1,sp.2.1]
    decide
  have e := (h.kind.resolve_right sp).info.2.2.2.1
  rw [e] at x
  unfold capacity
  split
  next two =>
    have y := card_sdiff_add_card_eq_card h.small
    have c := h.card
    rw [two] at e c
    rw [show half 2 = 1 by rfl,mul_one] at e
    have j := Nat.mul_le_mul_left d h.size.le
    rw [two] at j
    have z := spareArea (B:=b.B \ b.X) a (h.small.trans h.sub) h.tight (sdiff_subset.trans h.sub)
      disjoint_sdiff_self_left (by omega)
    unfold zone spare
    rw [ite_eq_right sp,extra,ite_eq_left two,card_union_of_disjoint disjoint_sdiff_self_right,x]
    exact Nat.add_le_add_left (by rw [show d = (b.B \ b.X).card by omega];exact z) _
  omega

lemma later (a : Adm (d*m) H) (hd : 2 ≤ d) (h : Pick d m H b)
    (s : J ⊆ H \ b.B) (j : Pick d m J u) : Disjoint (spare d b) u.area := by
  by_cases sp : Special d b.a b.B b.X
  · simp [spare,sp]
  by_cases e : b.a = 2
  · have sub := j.sub.trans (s.trans sdiff_subset)
    have y := h.max u.a j.size _ _ ⟨sub,j.kind⟩
    have n : ¬ Special d u.a u.B u.X := by
      intro v
      have k : Special d 2 u.B u.X := v.2.1 ▸ v
      exact sp (h.prefer e _ sub _ k)
    have x := (j.kind.resolve_right n).info.2.2.2.1
    have := j.pos
    rw [show half u.a = 1 by unfold half;omega,mul_one] at x
    have cut := (maximalOutside a hd h).excluded u.X (j.small.trans (j.sub.trans s)) x
    apply disjoint_left.mpr
    intro p i r
    obtain ⟨v,c⟩ := mem_powersetCard.mp (shadowP (spareShadow i))
    have z := card_le_card (subset_inter (mem_powersetCard.mp r).1 v)
    rw [card_sdiff,inter_comm,j.tight.2] at cut
    omega
  simp [spare,sp,extra,e]

-- The local condition uses one fixed weight function for each residual G.
def Five (d : ℕ) (c r l : ℝ) :=
  ∀ n : ℕ, 1 ≤ n → c * (d*n:ℕ) ≤ (1-r) * ((capacity d n:ℝ) - l) - 1

def bad (B R : Fam α) (w : Finset α → ℝ) (r : ℝ) :=
  (allP B).filter (fun p => r < w p ∨ p ∈ shadow R)

structure Weights (k : ℕ) (G : Fam α) (c : ℝ) (w : Finset α → ℝ) : Prop where
  val : ∀ p, 0 ≤ w p ∧ w p ≤ 1
  supp : ∀ p, w p ≠ 0 → p ∈ pairs G k
  mass : c * G.card ≤ ∑ p ∈ pairs G k, w p

def Local (d m : ℕ) (G : Fam α) (r l : ℝ) (w : Finset α → ℝ) :=
  ∀ H R B : Fam α, G ⊆ R → Outside (d*m) d H B R →
    ∀ n, 1 ≤ n → n < m → B.card = d*n → ((bad B R w r).card:ℝ) ≤ l

def Input (α : Type) [DecidableEq α] (d m : ℕ) (c r l : ℝ) :=
  ∀ G : Fam α, Residual d m G →
    ∃ w, Weights (d*m) G c w ∧ Local d m G r l w

structure Params (d m : ℕ) (c r l : ℝ) : Prop where
  hd : 2 ≤ d
  hm : 1 ≤ m
  pos : 0 < c
  nonneg : 0 ≤ r
  lt : r < 1
  cost : 0 ≤ l
  five : Five d c r l

def keep (d : ℕ) (b : Pack α) (R : Fam α) (w : Finset α → ℝ) (r : ℝ) :=
  zone d b \ bad b.B R w r
variable {w : Finset α → ℝ}
lemma stepCost (a : Adm (d*m) H) (v : Params d m c r l) (h : Pick d m H b)
    (s : G ⊆ H \ b.B) (y : Local d m G r l w) :
    c * (b.B.card:ℝ) + 1 ≤ (1-r) * ((keep d b (H \ b.B) w r).card:ℝ) := by
  have z := y H _ _ s (maximalOutside a v.hd h) _ h.pos h.size h.card
  have i : (capacity d b.a:ℝ) ≤ ((keep d b (H \ b.B) w r).card:ℝ) +
      ((bad b.B (H \ b.B) w r).card:ℝ) := by
    exact_mod_cast (enough a h).trans (show (zone d b).card ≤ (keep d b (H \ b.B) w r).card +
      (bad b.B (H \ b.B) w r).card by
      unfold keep
      have := card_sdiff_add_card_inter (zone d b) (bad b.B (H \ b.B) w r)
      have := card_le_card (show zone d b ∩ bad b.B (H \ b.B) w r ⊆ bad b.B (H \ b.B) w r from inter_subset_right)
      omega)
  have t := v.five _ h.pos
  rw [h.card]
  have u := mul_le_mul_of_nonneg_left (show (capacity d b.a:ℝ)-l ≤
    ((keep d b (H \ b.B) w r).card:ℝ) by linarith) (sub_nonneg.mpr v.lt.le)
  linarith

end
end BES.Nine
end
