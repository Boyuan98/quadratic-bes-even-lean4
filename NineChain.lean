module
public import Theorem62
@[expose] public section
namespace BES.Nine
open Finset Block Incidence Six LinkCount External
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q : Finset α}
variable {d m i j k n : ℕ} {b u : Pack α} {I E : Finset (Pack α)}
variable {c r l : ℝ}

def half (n : ℕ) := (n+1)/2
-- Ordinary chains retain a single monotone family on the whole interval.
structure Chain (d n : ℕ) (B X : Fam α) : Prop where
  pos : 1 ≤ n
  seq : ∃ f : ℕ → Fam α, f (half n) = X ∧ f n = B ∧
    (∀ i, half n ≤ i → i ≤ n → Tight (f i) ∧ (f i).card = d*i) ∧
    ∀ i j, half n ≤ i → i ≤ j → j ≤ n → f i ⊆ f j

def Special (d n : ℕ) (B X : Fam α) :=
  d = 12 ∧ n = 2 ∧ X ⊆ B ∧ Tight B ∧ B.card = 24 ∧ Tight X ∧ X.card = 18
def Candidate (d n : ℕ) (H B X : Fam α) :=
  B ⊆ H ∧ (Chain d n B X ∨ Special d n B X)
structure Residual (d m : ℕ) (G : Fam α) : Prop where
  small : Adm d G
  adm : Adm (d*m) G
  ordinary : ∀ n, 1 ≤ n → n < m → ∀ B ⊆ G, ∀ X, ¬ Chain d n B X
  special : d = 12 → 2 ≤ m → ∀ B ⊆ G, ∀ X ⊆ B, Tight B → B.card = 24 → Tight X → X.card ≠ 18

lemma halfLe (i : ℕ) : half i ≤ i := by unfold half;omega
lemma Chain.info (h : Chain d n B X) :
    Tight B ∧ B.card = d*n ∧ Tight X ∧ X.card = d*half n ∧ X ⊆ B ∧
    ∀ i, half n ≤ i → i ≤ n → ∃ T ⊆ B, Tight T ∧ T.card = d*i ∧ X ⊆ T := by
  obtain ⟨f,rfl,rfl,t,g⟩ := h.seq
  have l := halfLe n
  exact ⟨(t _ l le_rfl).1,(t _ l le_rfl).2,(t _ le_rfl l).1,(t _ le_rfl l).2,g _ _ le_rfl l le_rfl,
    fun i x y => ⟨_,g _ _ x y le_rfl,(t _ x y).1,(t _ x y).2,g _ _ le_rfl x y⟩⟩

lemma one (t : Tight B) (e : B.card = d) : Chain d 1 B B :=
  ⟨le_rfl,fun _ => B,rfl,rfl,fun i x y => by
    have z : i = 1 := by unfold half at x;omega
    exact ⟨t,by simp [z,e]⟩,fun _ _ _ _ _ => Subset.rfl⟩

lemma append (h : Chain d n B X ∨ Special d n B X) (s : B ⊆ T) (t : Tight T)
    (e : T.card = d*(n+1)) : ∃ Y, Chain d (n+1) T Y := by
  have v : ∃ f : ℕ → Fam α, f n = B ∧
      (∀ i, half (n+1) ≤ i → i ≤ n → Tight (f i) ∧ (f i).card = d*i) ∧
      ∀ i j, half (n+1) ≤ i → i ≤ j → j ≤ n → f i ⊆ f j := by
    rcases h with g|⟨rfl,rfl,_,b,c,_⟩
    · obtain ⟨f,_,u,m,l⟩ := g.seq
      exact ⟨f,u,fun i x => m i (by unfold half at *;omega),
        fun i j x => l i j (by unfold half at *;omega)⟩
    exact ⟨fun _ => B,rfl,fun i x y => ⟨b,by change B.card = 12*i;unfold half at x;omega⟩,fun _ _ _ _ _ => Subset.rfl⟩
  obtain ⟨f,rfl,z,w⟩ := v
  let g := fun i => if i ≤ n then f i else T
  refine ⟨_,⟨by omega,g,rfl,by simp [g],?_,?_⟩⟩
  · intro i x y
    unfold g
    split
    · exact z i x (by assumption)
    · exact ⟨t,by rw [show i=n+1 by omega,e]⟩
  intro i j x y l
  unfold g
  split_ifs <;> first | exact Subset.rfl | exact w i j x y (by omega) |
    exact (w i n x (by omega) le_rfl).trans s | omega

structure Pick (d m : ℕ) (H : Fam α) (b : Pack α) : Prop where
  sub : b.B ⊆ H
  size : b.a < m
  kind : Chain d b.a b.B b.X ∨ Special d b.a b.B b.X
  max : ∀ j < m, ∀ T Y, Candidate d j H T Y → j ≤ b.a
  prefer : b.a = 2 → ∀ T ⊆ H, ∀ Y, Special d 2 T Y → Special d b.a b.B b.X

lemma Pick.pos (h : Pick d m H b) : 1 ≤ b.a :=
  h.kind.elim Chain.pos fun s => by rw [s.2.1];decide
lemma Pick.top (h : Pick d m H b) : Tight b.B :=
  h.kind.elim (fun s => s.info.1) fun s => s.2.2.2.1
lemma Pick.card (h : Pick d m H b) : b.B.card = d*b.a := by
  rcases h.kind with g|s
  · exact g.info.2.1
  rw [s.1,s.2.1,s.2.2.2.2.1]
lemma Pick.small (h : Pick d m H b) : b.X ⊆ b.B :=
  h.kind.elim (fun s => s.info.2.2.2.2.1) fun s => s.2.2.1
lemma Pick.tight (h : Pick d m H b) : Tight b.X :=
  h.kind.elim (fun s => s.info.2.2.1) fun s => s.2.2.2.2.2.1

lemma pick (a : Adm (d*m) H) (hm : 1 ≤ m) (n : ¬ Residual d m H) : ∃ b, Pick d m H b := by
  let Q := fun i => ∃ B X, Candidate d i H B X
  have ne : ((range m).filter Q).Nonempty := by
    by_contra bad
    have z : ∀ i < m, ∀ B X, ¬ Candidate d i H B X :=
      fun i l B X v => bad ⟨i,mem_filter.mpr ⟨mem_range.mpr l,B,X,v⟩⟩
    apply n
    refine ⟨?_,a,fun i _ l B s X h => z _ l _ _ ⟨s,.inl h⟩,?_⟩
    · by_cases eq : m = 1
      · simpa [eq] using a
      refine ⟨a.1,?_⟩
      intro T s t l
      have w := (a.2 T s t (l.trans (Nat.le_mul_of_pos_right d hm))).1
      refine ⟨w,?_⟩
      intro e
      by_contra! b
      exact z 1 (by omega) _ _ ⟨s,.inl (one ⟨t,by omega⟩ e)⟩
    intro hd l B s X v t c x y
    by_cases e : m = 2
    · rw [hd,e] at a
      have := tightSmall a s t (by omega)
      omega
    exact z 2 (by omega) _ _ ⟨s,.inr ⟨hd,rfl,v,t,c,x,y⟩⟩
  obtain ⟨i,v,mx⟩ := exists_max_image _ id ne
  obtain ⟨l,B,X,s,g⟩ := mem_filter.mp v
  have max : ∀ j < m, ∀ T Y, Candidate d j H T Y → j ≤ i :=
    fun j u T Y w => mx j (mem_filter.mpr ⟨mem_range.mpr u,T,Y,w⟩)
  by_cases sp : i = 2 ∧ ∃ T ⊆ H, ∃ Y, Special d 2 T Y
  · obtain ⟨rfl,T,h,Y,k⟩ := sp
    exact ⟨⟨T,Y,2⟩,h,mem_range.mp l,.inr k,max,fun _ _ _ _ _ => k⟩
  exact ⟨⟨B,X,i⟩,s,mem_range.mp l,g,max,fun e T u Y h => (sp ⟨e,T,u,Y,h⟩).elim⟩

lemma maximalOutside (a : Adm (d*m) H) (_hd : 2 ≤ d) (h : Pick d m H b) :
    Outside (d*m) d H b.B (H \ b.B) := by
  have c := h.card
  have slack : b.B.card + d ≤ d*m := by
    rw [c,← Nat.mul_succ]
    exact Nat.mul_le_mul_left d h.size
  refine ⟨a,h.sub,sdiff_subset,h.top,disjoint_sdiff_self_right,slack,?_⟩
  intro T s e
  by_contra! bad
  have sub := union_subset h.sub (s.trans sdiff_subset)
  have dis := card_union_of_disjoint (Disjoint.mono_right s disjoint_sdiff_self_right)
  have ne := h.top.1.mono (show b.B ⊆ b.B ∪ T from subset_union_left)
  have v := card_sdiff_add_card_inter (V T) (V b.B)
  have u := counts b.B T
  rw [inter_comm] at v
  have z := h.top.2
  have low := (a.2 _ sub ne (by omega)).1
  have t : Tight (b.B ∪ T) := ⟨ne,by omega⟩
  have y := tightSmall a sub t (by omega)
  have eq : (b.B ∪ T).card = d*(b.a+1) := by rw [Nat.mul_succ];omega
  rw [eq] at y
  obtain ⟨Y,g⟩ := append h.kind subset_union_left t eq
  have := h.max _ (show b.a+1 < m by by_contra! bad;exact y.not_ge (Nat.mul_le_mul_left d bad)) _ Y ⟨sub,.inl g⟩
  omega

end
end BES.Nine
end
