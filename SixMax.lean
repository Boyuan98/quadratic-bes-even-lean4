module
public import SixBins
@[expose] public section
namespace BES.Six
open Finset Block Chains Reserve TypeA TypeB Incidence Growth GlobalCount Charge LinkCount
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}
variable {C I L : Finset (Fam α)} {M P U Z H E : Fam α}
open External
variable {m n i j r d : ℕ} {b : Pack α} {D₁ D₂ : Finset (Pack α)}

def Depth (i : ℕ) (X : Fam α) := X.card = 6*i ∨ (4 ≤ i ∧ i ≤ 7 ∧ X.card = 24)

structure Ladder (H B : Fam α) (n : ℕ) : Prop where
  sub : B ⊆ H
  pos : 1 ≤ n
  top : Tight B
  size : B.card = 6*n
  levels : ∀ i, (n+1)/2 ≤ i → i ≤ n →
    ∃ X ⊆ B, Tight X ∧ Depth i X ∧
      ∀ j, i ≤ j → j ≤ n → ∃ T ⊆ B, Tight T ∧ T.card = 6*j ∧ X ⊆ T

lemma seed (s : B ⊆ H) (t : Tight B) (c : B.card = 6) : Ladder H B 1 :=
  ⟨s,le_rfl,t,c,fun i l r => ⟨B,Subset.rfl,t,.inl (by omega),
    fun j u v => ⟨_,Subset.rfl,t,by omega,Subset.rfl⟩⟩⟩

lemma climb (h : Ladder H B n) (s : B ⊆ T) (u : T ⊆ H) (t : Tight T)
    (c : T.card = 6*(n+1)) : Ladder H T (n+1) := by
  refine ⟨u,by omega,t,c,?_⟩
  intro i l r
  by_cases top : i=n+1
  · exact ⟨T,Subset.rfl,t,.inl (by omega),fun j y z => ⟨T,Subset.rfl,t,by omega,Subset.rfl⟩⟩
  obtain ⟨X,x,v,d,w⟩ := h.levels i (by omega) (by omega)
  refine ⟨X,x.trans s,v,d,?_⟩
  intro j p q
  by_cases old : j ≤ n
  · obtain ⟨A,g,a,b,e⟩ := w j p old
    exact ⟨A,g.trans s,a,b,e⟩
  exact ⟨T,Subset.rfl,t,by omega,x.trans s⟩

structure Best (m : ℕ) (H : Fam α) (b : Pack α) : Prop extends OK m H b where
  tight : Tight b.X
  depth : Depth b.lo b.X
  ladder : Ladder H b.B b.a
  exc : m=3 → b.a=1
  max : ∀ n < m, ∀ B, Ladder H B n → m ≠ 3 → n ≤ b.a

lemma best (hm : 2 ≤ m) (n : ¬ NoSix H) : ∃ b, Best m H b := by
  unfold NoSix at n
  push Not at n
  obtain ⟨B,s,t,c⟩ := n
  let P := fun i => (∃ T, Ladder H T i) ∧ (m=3 → i=1)
  have u : 1 ∈ (range m).filter P :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),⟨B,seed s t c⟩,fun _ => rfl⟩
  obtain ⟨i,h,v⟩ := exists_max_image _ id ⟨1,u⟩
  obtain ⟨r,⟨T,l⟩,e⟩ := mem_filter.mp h
  have := l.pos
  obtain ⟨X,x,z,d,w⟩ := l.levels ((i+1)/2) le_rfl (by omega)
  exact ⟨⟨T,X,i⟩,⟨l.sub,l.pos,mem_range.mp r,l.top,l.size,x,w⟩,z,d,l,e,
    fun j y A g ne => v j (mem_filter.mpr ⟨mem_range.mpr y,⟨A,g⟩,fun eq => (ne eq).elim⟩)⟩

lemma outsideMax (a : Adm (6*m) H) (h : Best m H b) :
    Outside (6*m) (if m=3 then 12 else 6) H b.B (H \ b.B) := by
  have c := h.card
  have p := h.size
  have x := h.exc
  have slack : b.B.card + (if m=3 then 12 else 6) ≤ 6*m := by split <;> omega
  refine ⟨a,h.sub,sdiff_subset,h.top,disjoint_sdiff_self_right,slack,?_⟩
  intro T s e
  by_contra! bad
  have sub := union_subset h.sub (s.trans sdiff_subset)
  have d := card_union_of_disjoint (Disjoint.mono_right s disjoint_sdiff_self_right)
  have ne := h.top.1.mono (show b.B ⊆ b.B ∪ T from subset_union_left)
  have v := card_sdiff_add_card_inter (V T) (V b.B)
  have u := counts b.B T
  rw [inter_comm] at v
  have z := h.top.2
  have low := (a.2 _ sub ne (by omega)).1
  have t : Tight (b.B ∪ T) := ⟨ne,by omega⟩
  have y := tightSmall a sub t (by omega)
  have ex : m ≠ 3 := by split_ifs at * <;> omega
  rw [ite_eq_right ex] at e
  have ladder := climb h.ladder subset_union_left sub t (by omega)
  have := h.max _ (by omega : b.a+1 < m) _ ladder ex
  omega

lemma restricted (a : Adm k H) (s : G ⊆ H) : Adm k G :=
  ⟨tripleSub a s,fun T u => a.2 T (u.trans s)⟩

lemma extendOutside (o : Outside k d H B G) {j : ℕ} (s : J ⊆ G)
    (bound : J.card = j) (v : (V J \ V B).card ≤ j) (l : B.card+j ≤ k) :
    Tight (B ∪ J) ∧ B.card+j < k := by
  have eq := card_union_of_disjoint (Disjoint.mono_right s o.sep)
  have sub := union_subset o.block (s.trans o.rest)
  have n := o.tight.1.mono (show B ⊆ B ∪ J from subset_union_left)
  have lo := (o.adm.2 _ sub n (by omega)).1
  have h := counts B J
  have e := card_sdiff_add_card_inter (V J) (V B)
  rw [inter_comm] at e
  have c := o.tight.2
  have t : Tight (B ∪ J) := ⟨n,by omega⟩
  have := tightSmall o.adm sub t (by omega)
  exact ⟨t,by omega⟩

end BES.Six
end
