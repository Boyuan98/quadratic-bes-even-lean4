module
public import GreedyExpand
@[expose] public section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}

def Board.atPair (H : Board ι r k j) (p : Finset ℕ) :=
  univ.filter (fun x => p ∈ H.pay x)

def Board.atCrit (H : Board ι r k j) (x : ι) (q : ℕ) :=
  (univ : Finset ι).powerset.filter (fun C => H.Crit C ∧ x ∈ C ∧ C.card = q)

@[simp] lemma atPairMem : f ∈ H.atPair p ↔ p ∈ H.pay f := by simp [Board.atPair]
@[simp] lemma atCritMem : C ∈ H.atCrit x q ↔ H.Crit C ∧ x ∈ C ∧ C.card = q := by
  simp [Board.atCrit]

structure Board.Regular (H : Board ι r k j) (n g : ℕ) (h : ℕ → ℕ) : Prop where
  large : r*k+2 ≤ n
  kk : 2 ≤ k
  loc : ∀ i, H.pt i ⊆ range n
  under : ∀ U : Finset ℕ, (choices univ H.pt U).card ≤ U.card^(r+2)
  degree : ∀ p ∈ (range n).powersetCard 2, (H.atPair p).card = g
  degLim : g ≤ 2*j*n^r
  links : ∀ x q, (H.atCrit x q).card = h q
  some : Nonempty ι

lemma Board.Regular.pos (w : H.Regular n g h) : 1 ≤ n := by have := w.large;omega
lemma Board.Regular.v (w : H.Regular n g h) (S : Finset ι) : H.v S ⊆ range n :=
  biUnion_subset.mpr (fun _ _ => w.loc _)
lemma Board.Regular.paid (w : H.Regular n g h) (S : Finset ι) :
    H.paid S ⊆ (range n).powersetCard 2 :=
  fun _ m => mem_powersetCard.mpr ⟨(pairInfo m).1.trans (w.v _),(pairInfo m).2⟩

lemma Board.Regular.candidates (w : H.Regular n g h) : Fintype.card ι ≤ n^(r+2) := by
  have eq : choices univ H.pt (range n) = univ := filter_true_of_mem (fun i _ => w.loc i)
  have z := w.under (range n)
  rwa [eq,card_range,card_univ] at z

def box (r l : ℕ) := 2^(l^(r+2))

lemma boxPos (r l : ℕ) : 1 ≤ box r l := by change 0 < 2^(l^(r+2)); positivity
lemma boxMono (r : ℕ) (u : a ≤ b) : box r a ≤ box r b :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left u _)

variable {D₀ : Finset (Finset ι)}

/-- Bound all sets of candidates exposing at most a vertices outside W. -/
lemma Board.Regular.count (w : H.Regular n g h)
    (ha : a ≤ n) (hw : W.card+a ≤ l)
    (u : ∀ C ∈ D₀, (H.v C \ W).card ≤ a) :
    D₀.card ≤ n^a * box r l := by
  have y : D₀ ⊆ ((range n).powersetCard a).biUnion
      (fun t => (choices univ H.pt (W ∪ t)).powerset) := by
    intro C c
    have sub : H.v C \ W ⊆ range n := sdiff_subset.trans (w.v C)
    obtain ⟨t,e,s,m⟩ := exists_subsuperset_card_eq sub (u C c) (by rwa [card_range])
    refine mem_biUnion.mpr ⟨t,mem_powersetCard.mpr ⟨s,m⟩,mem_powerset.mpr ?_⟩
    intro i z
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro p v
    by_cases q : p ∈ W
    · exact mem_union_left _ q
    exact mem_union_right _ (e (mem_sdiff.mpr ⟨vMem z v,q⟩))
  have b : ∀ t ∈ (range n).powersetCard a, (choices univ H.pt (W ∪ t)).powerset.card ≤ box r l := by
    intro t m
    have le := card_union_le W t
    rw [(mem_powersetCard.mp m).2] at le
    rw [card_powerset]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (w.under _)).trans (boxMono _ (le.trans hw))
  apply (coverCounting y b).trans
  rw [card_powersetCard,card_range]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

lemma Board.Regular.countOne (w : H.Regular n g h)
    (ha : a ≤ n) (hw : W.card+a ≤ l) (u : ∀ i ∈ S, (H.pt i \ W).card ≤ a) :
    S.card ≤ n^a * box r l := by
  let f := fun i : ι => ({i} : Finset ι)
  have z : ∀ C ∈ S.image f, (H.v C \ W).card ≤ a := by
    intro C m
    obtain ⟨i,t,rfl⟩ := mem_image.mp m
    simpa [f] using u i t
  have q := w.count ha hw z
  rwa [card_image_of_injective _ (show Function.Injective f by intro x y; simp [f])] at q

def linkCap (r k : ℕ) := box r (r+2+r*k)

lemma Board.Regular.link (w : H.Regular n g h) (l : 3 ≤ q) (u : q ≤ k) :
    h q ≤ n^(r*(q-1)) * linkCap r k := by
  obtain ⟨x⟩ := w.some
  rw [← w.links x q]
  have a := Nat.mul_le_mul_left r (show q-1 ≤ k by omega)
  have b := w.large
  apply w.count (W:=H.pt x) (by omega) (by rw [H.ar];omega)
  intro C m
  obtain ⟨c,p,e⟩ := atCritMem.mp m
  rw [c.cut p,card_erase_of_mem p,e]

end
end BES.Greedy
end
