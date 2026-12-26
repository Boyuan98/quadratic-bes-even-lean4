module
public import NineApps
public import Theorem81
public import SevenSelection
public import Recurrence
@[expose] public section
namespace BES.Ten
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}

structure Span (G S : Fam α) (i : ℕ) : Prop where
  sub : S ⊆ G
  ne : S.Nonempty
  c : S.card = i
  v : (V S).card ≤ i+2

lemma spanBox (a : Box G S i) : Span G S i :=
  ⟨a.sub,a.t.1,a.c,by rw [a.t.2,a.c]⟩

lemma Span.force (h : Span G S i) (a : Adm k G) (l : i ≤ k) : Box G S i ∧ i < k := by
  have e := h.c
  have v := h.v
  obtain ⟨x,y⟩ := a.2 S h.sub h.ne (by omega)
  exact ⟨⟨h.sub,⟨h.ne,by omega⟩,e⟩,by omega⟩

lemma Span.join (x : Span G S i) (y : Span G T j) (d : Disjoint S T)
    (s : p ∈ allP S) (t : p ∈ allP T) : Span G (S ∪ T) (i+j) := by
  refine ⟨union_subset x.sub y.sub,x.ne.mono subset_union_left,
    by rw [card_union_of_disjoint d,x.c,y.c],?_⟩
  obtain ⟨u,c⟩ := mem_powersetCard.mp s
  have := card_le_card (subset_inter u (mem_powersetCard.mp t).1)
  have := counts S T
  have := x.v
  have := y.v
  omega

structure Ordinary (m : ℕ) (G : Fam α) : Prop where
  adm : Adm (12*m) G
  ordinary : ∀ n, 1 ≤ n → n < m → ∀ B ⊆ G, ∀ X, ¬ Chain 12 n B X

lemma weaken (h : Residual 12 m G) : Ordinary m G := ⟨h.adm,h.ordinary⟩

lemma noPairRun (h : Ordinary m G) (hm : 2 ≤ m)
    (x : Span G X 24) (y : Span G Y 36) (s : X ⊆ Y) : False := by
  obtain ⟨a,l⟩ := x.force h.adm (by omega)
  obtain ⟨b,t⟩ := y.force h.adm (by omega)
  apply h.ordinary 3 (by decide) (by omega) Y b.sub X
  refine ⟨by decide,fun i => if i = 2 then X else Y,rfl,rfl,?_,?_⟩
  · intro i u v
    change 2 ≤ i at u
    rcases (show i = 2 ∨ i = 3 by omega) with rfl|rfl
    · exact ⟨a.t,a.c⟩
    exact ⟨b.t,b.c⟩
  intro i j u v w
  change 2 ≤ i at u
  dsimp only
  split_ifs <;> first | exact Subset.rfl | exact s | omega

lemma no2436 (h : Residual 12 m G) (hm : 2 ≤ m)
    (x : Span G X 24) (y : Span G Y 36) (s : X ⊆ Y) : False :=
  noPairRun (weaken h) hm x y s

lemma no1824 (h : Residual 12 m G) (hm : 2 ≤ m)
    (x : Span G X 18) (y : Span G Y 24) (s : X ⊆ Y) : False := by
  have a := (x.force h.adm (by omega)).1
  have b := (y.force h.adm (by omega)).1
  exact h.special rfl hm Y b.sub X s b.t b.c a.t a.c

-- Formula (7). The index below is the target edge count, not the step number.
theorem noRun (h : Ordinary m G) (pos : 0 < i) (ev : i % 2 = 0)
    (le : i ≤ 12*m) (f : ℕ → Fam α)
    (grow : Monotone f)
    (run : ∀ n, i ≤ n → n ≤ 12*m → n ≤ 2*i+8 → n % 2 = 0 → Span G (f n) n) :
    False := by
  let a := (i+10)/12
  have la : 1 ≤ a := by unfold a;omega
  have lo : i ≤ 12*a := by unfold a;omega
  have hi : 12*(2*a-1) ≤ 2*i+8 := by unfold a;omega
  by_cases z : m ≤ 2*a-1
  · have t := run (12*m) le le_rfl (by omega) (by omega)
    exact lt_irrefl _ (t.force h.adm le_rfl).2
  apply h.ordinary (2*a-1) (by omega) (by omega) _ (run (12*(2*a-1))
    (by omega) (by omega) hi (by omega)).sub (f (12*half (2*a-1)))
  refine ⟨by omega,fun j => f (12*j),rfl,rfl,?_,fun _ _ _ v _ => grow (by omega)⟩
  intro j x y
  unfold half at x
  have t := (run (12*j) (by omega) (by omega) (by omega) (by omega)).force h.adm (by omega)
  exact ⟨t.1.t,t.1.c⟩

def reach (m i : ℕ) := if i ≤ 7 then 23 else min (12*m-1) (4*i+25)
structure Tall (m : ℕ) (L : Fam α) (p : Finset α) (i : ℕ) : Prop where
  odd : i % 2 = 1
  low : 3 ≤ i
  high : i ≤ 6*m
  path : ∃ f : ℕ → Fam α, Monotone f ∧ ∀ n, i ≤ n → n ≤ reach m i → n % 2 = 1 →
    Box L (f n) n ∧ p ∈ allP (f n)

lemma Tall.first (t : Tall m L p i) : Witness L p i := by
  obtain ⟨f,_,w⟩ := t.path
  have := t.high
  have := t.low
  obtain ⟨a,b⟩ := w i le_rfl (by unfold reach;split <;> omega) t.odd
  exact a.wit b

-- A fixed offset may include the block itself and an external witness.
lemma tallOffset (h : Residual 12 m G) (hm : 2 ≤ m) (t : Tall m L p i)
    (s : L ⊆ G) (a : Span G A j) (v : p ∈ allP A)
    (o : j % 2 = 1) (l : j ≤ 11)
    (dis : ∀ T n, Box L T n → p ∈ allP T → n+j ≤ 12*m → Disjoint A T) : False := by
  obtain ⟨f,g,w⟩ := t.path
  have oi := t.odd
  have li := t.low
  have hi := t.high
  let F := fun n => A ∪ f (n-j)
  have mono : Monotone F := fun _ _ e => union_subset_union Subset.rfl (g (Nat.sub_le_sub_right e _))
  have y : ∀ n, i+j ≤ n → n ≤ 12*m → n-j ≤ reach m i → n%2=0 → Span G (F n) n := by
    intro n x e u r
    obtain ⟨b,c⟩ := w (n-j) (by omega) u (by omega)
    have z := a.join (spanBox (liftBox b s)) (dis _ _ b c (by omega)) v c
    rwa [Nat.add_sub_of_le (show j ≤ n by omega)] at z
  by_cases e : i ≤ 7
  · rw [reach,ite_eq_left e] at y
    exact no1824 h hm (y 18 (by omega) (by omega) (by omega) rfl)
      (y 24 (by omega) (by omega) (by omega) rfl) (mono (by decide : 18 ≤ 24))
  apply noRun (i:=i+j) (weaken h) (by omega) (by omega) (by omega) F mono
  intro n x z r u
  exact y n x z (by rw [reach,ite_eq_right e];omega) u

theorem tallOther (h : Residual 12 m G) (hm : 2 ≤ m) (t : Tall m L p i)
    (s : L ⊆ G) (a : Box G A b) (d : Disjoint A L) (v : p ∈ allP A)
    (e : b = 4 ∨ b = 6) (y : Box G T j) (u : Disjoint A T) (o : j % 2 = 1)
    (l : j ≤ 5) (z : q ∈ allP A) (x : q ∈ allP T) (ne : p ≠ q ∨ Disjoint T L) : False := by
  apply tallOffset h hm t s ((spanBox a).join (spanBox y) u z x)
    (allMono subset_union_left v) (by omega) (by omega)
  intro W n w r bound
  have dw := Disjoint.mono_right w.sub d
  refine disjoint_union_left.mpr ⟨dw,?_⟩
  rcases ne with nn|dd
  · exact separate h.adm a.sub y.sub (w.sub.trans s) a.t y.t w.t u dw
      (by rw [a.c,y.c,w.c];omega) (mem_powersetCard.mp z).2 (mem_powersetCard.mp v).2
      nn.symm (mem_powersetCard.mp x).1 (mem_powersetCard.mp z).1
      (mem_powersetCard.mp r).1 (mem_powersetCard.mp v).1
  exact Disjoint.mono_right w.sub dd

end
end BES.Ten
end
