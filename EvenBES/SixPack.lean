module
public import Theorem61
@[expose] public section
namespace BES.Six
open Finset Block Chains Reserve TypeA TypeB Incidence Growth GlobalCount Charge LinkCount
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}
variable {C I L : Finset (Fam α)} {M P U Z H E : Fam α}
variable {m : ℕ}
structure Pack (α : Type) where
  B : Fam α
  X : Fam α
  a : ℕ

abbrev allP (B : Fam α) := (V B).powersetCard 2
def Pack.area (b : Pack α) := allP b.X
def Pack.lo (b : Pack α) := (b.a+1)/2
structure OK (m : ℕ) (H : Fam α) (b : Pack α) : Prop where
  sub : b.B ⊆ H
  pos : 1 ≤ b.a
  size : b.a < m
  top : Tight b.B
  card : b.B.card = 6*b.a
  small : b.X ⊆ b.B
  choices : ∀ j, b.lo ≤ j → j ≤ b.a → ∃ T ⊆ b.B, Tight T ∧ T.card = 6*j ∧ b.X ⊆ T

lemma allMono (s : B ⊆ T) : allP B ⊆ allP T := by
  intro p h
  obtain ⟨v,c⟩ := mem_powersetCard.mp h
  exact mem_powersetCard.mpr ⟨v.trans (monoV s),c⟩

lemma tightSmall (a : Adm k H) (s : B ⊆ H) (t : Tight B) (l : B.card ≤ k) : B.card < k := by
  have := (a.2 B s t.1 l).2
  have := t.2
  omega

lemma meetGlue (a : Adm k H) (s : B ⊆ H) (t : Tight B) (u : T ⊆ H) (w : Tight T)
    (d : Disjoint B T) (l : B.card+T.card ≤ k) (h : (allP B ∩ allP T).Nonempty) :
    Tight (B ∪ T) ∧ B.card+T.card < k ∧ (allP B ∩ allP T).card ≤ 1 := by
  obtain ⟨p,r⟩ := h
  obtain ⟨x,y⟩ := mem_inter.mp r
  obtain ⟨v,c⟩ := mem_powersetCard.mp x
  have b := card_le_card (subset_inter v (mem_powersetCard.mp y).1)
  obtain ⟨z,f,e⟩ := glue a s u t w d l (by omega)
  refine ⟨z,f,?_⟩
  have inc : allP B ∩ allP T ⊆ (V B ∩ V T).powersetCard 2 := by
    intro q g
    obtain ⟨i,j⟩ := mem_inter.mp g
    obtain ⟨h,o⟩ := mem_powersetCard.mp i
    exact mem_powersetCard.mpr ⟨subset_inter h (mem_powersetCard.mp j).1,o⟩
  exact (card_le_card inc).trans (by rw [card_powersetCard,e];decide)

variable {b : Pack α} {D₁ D₂ : Finset (Pack α)}
abbrev base (D : Finset (Pack α)) := D.biUnion Pack.area
abbrev tops (D : Finset (Pack α)) := D.biUnion Pack.B
abbrev volume (D : Finset (Pack α)) := ∑ b ∈ D, b.area.card
abbrev hi (D : Finset (Pack α)) := ∑ b ∈ D, b.a
abbrev low (D : Finset (Pack α)) := ∑ b ∈ D, b.lo

structure Cluster (m : ℕ) (D : Finset (Pack α)) : Prop where
  bound : hi D < m
  cost : volume D + 1 ≤ (base D).card + D.card
  choices : ∀ j, low D ≤ j → j ≤ hi D → ∃ T ⊆ tops D, Tight T ∧ T.card = 6*j ∧ base D ⊆ allP T

lemma groupAdd (a : Adm (6*m) H) (ok : ∀ z ∈ D₁, OK m H z)
    (pw : (D₁ : Set (Pack α)).PairwiseDisjoint Pack.B)
    (sub : D₂ ⊆ D₁) (g : Cluster m D₂) (u : b ∈ D₁) (n : b ∉ D₂)
    (join : (b.area ∩ base D₂).Nonempty) (lim : low D₂ + b.lo ≤ m) :
    Cluster m (insert b D₂) := by
  have h := ok b u
  have d : Disjoint b.B (tops D₂) := by
    apply disjoint_left.mpr
    intro e i j
    obtain ⟨z,y,v⟩ := mem_biUnion.mp j
    exact disjoint_left.mp (pw u (sub y) (fun eq => n (eq.symm ▸ y))) i v
  have l : tops D₂ ⊆ H := biUnion_subset.mpr fun z y => (ok z (sub y)).sub
  have a1 : low D₂ ≤ hi D₂ := sum_le_sum fun z y => by
    have := (ok z (sub y)).pos
    unfold Pack.lo; omega
  have a2 : b.lo ≤ b.a := by have := h.pos;unfold Pack.lo;omega
  have aux : ∀ j, low D₂+b.lo ≤ j → j ≤ hi D₂+b.a → j ≤ m →
      j < m ∧ (b.area ∩ base D₂).card ≤ 1 ∧
      ∃ T ⊆ tops (insert b D₂), Tight T ∧ T.card = 6*j ∧ base (insert b D₂) ⊆ allP T := by
    intro j c e y
    let x := min b.a (j-low D₂)
    obtain ⟨B,s,t,sz,xb⟩ := h.choices x (by unfold x;omega) (by unfold x;omega)
    obtain ⟨T,z,w,ts,vt⟩ := g.choices (j-x) (by unfold x;omega) (by unfold x;omega)
    have ds := Disjoint.mono s z d
    have vb : b.area ⊆ allP B := allMono xb
    have inc := inter_subset_inter vb vt
    obtain ⟨f,sm,count⟩ := meetGlue a (s.trans h.sub) t (z.trans l) w ds
      (by unfold x at *;omega) (join.mono inc)
    refine ⟨by unfold x at *;omega,(card_le_card inc).trans count,B ∪ T,?_,f,?_,?_⟩
    · unfold tops;rw [biUnion_insert];exact union_subset_union s z
    · rw [card_union_of_disjoint ds];unfold x at *;omega
    · unfold base;rw [biUnion_insert]
      exact union_subset (vb.trans (allMono subset_union_left)) (vt.trans (allMono subset_union_right))
  have bound : hi D₂+b.a < m := by
    by_contra! bad
    exact (lt_irrefl m) (aux m lim bad le_rfl).1
  have eq : hi (insert b D₂) = b.a + hi D₂ := sum_insert n
  refine ⟨by omega,?_,?_⟩
  · have c := (aux (hi D₂+b.a) (by omega) le_rfl bound.le).2.1
    have w := g.cost
    have y := card_union_add_card_inter b.area (base D₂)
    unfold volume base at *
    rw [sum_insert n,biUnion_insert,card_insert_of_notMem n]
    omega
  intro j e y
  have le : low (insert b D₂) = b.lo + low D₂ := sum_insert n
  exact (aux j (by omega) (by omega) (by omega)).2.2

def toll (m : ℕ) := if m=3 then 2 else 4

theorem repeats (a : Adm (6*m) H) (ok : ∀ z ∈ D₁, OK m H z)
    (pw : (D₁ : Set (Pack α)).PairwiseDisjoint Pack.B) :
    4*volume D₁ ≤ 4*(base D₁).card + toll m * D₁.card := by
  classical
  induction D₁ using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl|n
    · simp [volume]
    obtain ⟨b,u,mx⟩ := exists_max_image D Pack.a n
    have h := ok b u
    have small := h.size
    let P := fun E : Finset (Pack α) => b ∈ E ∧ Cluster m E
    have seed : P {b} := by
      refine ⟨by simp,?_⟩
      constructor
      · have := h.card; simp [hi];omega
      · simp [volume,base]
      intro j v w
      simp only [low,hi,sum_singleton] at v w
      obtain ⟨T,s,t,c,e⟩ := h.choices j v w
      exact ⟨T,by simpa [tops] using s,t,c,by simpa [base,Pack.area] using allMono e⟩
    obtain ⟨E,v,maxi⟩ := exists_max_image (D.powerset.filter P) card
      ⟨{b},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr u),seed⟩⟩
    obtain ⟨s,r,g⟩ := mem_filter.mp v
    have sub := mem_powerset.mp s
    have sep : Disjoint (base (D \ E)) (base E) := by
      apply disjoint_left.mpr
      intro p i j
      obtain ⟨z,q,y⟩ := mem_biUnion.mp i
      obtain ⟨l,o⟩ := mem_sdiff.mp q
      have lim : low E + z.lo ≤ m := by
        have less : low (E.erase b) ≤ hi (E.erase b) := sum_le_sum fun w _ => by unfold Pack.lo;omega
        have v1 : b.lo + low (E.erase b) = low E := add_sum_erase _ Pack.lo r
        have v2 : b.a + hi (E.erase b) = hi E := add_sum_erase _ Pack.a r
        have := mx z l
        have := g.bound
        unfold Pack.lo at v1 ⊢
        omega
      have plus := groupAdd a ok pw sub g l o ⟨p,mem_inter.mpr ⟨y,j⟩⟩ lim
      have f := maxi (insert z E) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset l sub),
        mem_insert_of_mem r,plus⟩)
      rw [card_insert_of_notMem o] at f
      omega
    have lt : D \ E ⊂ D := ⟨sdiff_subset,fun e => (mem_sdiff.mp (e u)).2 r⟩
    have x := ih _ lt (fun z m => ok z (mem_sdiff.mp m).1)
      (fun _ i _ j => pw (mem_sdiff.mp i).1 (mem_sdiff.mp j).1)
    have e : base D = base (D \ E) ∪ base E := by unfold base;rw [← union_biUnion,sdiff_union_of_subset sub]
    have c := g.cost
    have eb : E.card ≤ hi E := by
      have z : ∑ _z ∈ E, 1 ≤ hi E := sum_le_sum fun z r => (ok z (sub r)).pos
      simpa using z
    have bound := g.bound
    have vv : volume (D \ E) + volume E = volume D := sum_sdiff sub
    have cc := card_sdiff_add_card_eq_card sub
    rw [e,card_union_of_disjoint sep]
    unfold toll at *
    split_ifs at * <;> omega
end BES.Six
end
