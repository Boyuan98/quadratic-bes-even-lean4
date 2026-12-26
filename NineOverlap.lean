module
public import NineChain
@[expose] public section
namespace BES.Nine
open Finset Block Incidence Six LinkCount External
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q : Finset α}
variable {d m i j k n : ℕ} {b u : Pack α} {I E : Finset (Pack α)}
variable {c r l : ℝ}

-- Doubled indices. A single special step permits 3 and 4.
def floor2 (d : ℕ) (b : Pack α) :=
  if Special d b.a b.B b.X then 3 else 2 * half b.a
abbrev low2 (d : ℕ) (I : Finset (Pack α)) := ∑ b ∈ I, floor2 d b
def avail (l a j : ℕ) := l ≤ j ∧ j ≤ 2*a ∧ (j%2 = 0 ∨ l%2 = 1)
set_option maxHeartbeats 1200000 in
lemma splitIndex {x y a b : ℕ} (l : x ≤ 2*a) (r : y ≤ 2*b) (v : avail (x+y) (a+b) j) :
    ∃ i k, avail x a i ∧ avail y b k ∧ i+k=j := by
  let i := max x (j-2*b)
  by_cases h : avail x a i ∧ avail y b (j-i)
  · exact ⟨_,_,h.1,h.2,by unfold avail at v;unfold i;omega⟩
  exact ⟨i+1,j-(i+1),by unfold avail at *;unfold i at *;omega⟩

structure Ready (d m : ℕ) (H : Fam α) (b : Pack α) : Prop where
  sub : b.B ⊆ H
  size : b.a < m
  kind : Chain d b.a b.B b.X ∨ Special d b.a b.B b.X
lemma Ready.range (h : Ready d m H b) : floor2 d b ≤ b.a+1 ∧ floor2 d b ≤ 2*b.a := by
  unfold floor2 half
  split
  next v => rw [v.2.1];decide
  next v =>
    have := (h.kind.resolve_right v).pos
    omega

lemma choices (h : Ready d m H b) (v : avail (floor2 d b) b.a j) :
    ∃ T ⊆ b.B, Tight T ∧ 2*T.card = d*j ∧ b.area ⊆ allP T := by
  unfold avail floor2 at v
  split at v
  next sp =>
    obtain ⟨rfl,c,s,t,l,u,e⟩ := sp
    rcases (show j=3 ∨ j=4 by omega) with rfl|rfl
    · exact ⟨_,s,u,by rw [e],Subset.rfl⟩
    exact ⟨_,Subset.rfl,t,by rw [l],allMono s⟩
  next n =>
    have g := h.kind.resolve_right n
    obtain ⟨T,s,t,e,u⟩ := g.info.2.2.2.2.2 (j/2) (by omega) (by omega)
    refine ⟨_,s,t,?_,allMono u⟩
    rw [e,mul_left_comm,show 2*(j/2)=j by omega]

structure Bundle (d m : ℕ) (I : Finset (Pack α)) : Prop where
  bound : hi I < m
  cost : volume I + 1 ≤ (base I).card + I.card
  get : ∀ j, avail (low2 d I) (hi I) j →
    ∃ T ⊆ tops I, Tight T ∧ 2*T.card = d*j ∧ base I ⊆ allP T

lemma addBundle (a : Adm (d*m) H) (ok : ∀ z ∈ I, Ready d m H z)
    (pw : (I : Set (Pack α)).PairwiseDisjoint Pack.B)
    (sub : E ⊆ I) (g : Bundle d m E) (u : b ∈ I) (n : b ∉ E)
    (join : (b.area ∩ base E).Nonempty) (lim : floor2 d b + low2 d E ≤ 2*m) :
    Bundle d m (insert b E) := by
  have h := ok b u
  have dis : Disjoint b.B (tops E) := by
    apply disjoint_left.mpr
    intro e i j
    obtain ⟨z,y,v⟩ := mem_biUnion.mp j
    exact disjoint_left.mp (pw u (sub y) (fun eq => n (eq.symm ▸ y))) i v
  have l : tops E ⊆ H := biUnion_subset.mpr fun z y => (ok z (sub y)).sub
  have a1 : low2 d E ≤ 2*hi E := by
    unfold hi
    rw [mul_sum]
    exact sum_le_sum fun z y => (ok z (sub y)).range.2
  have a2 := h.range.2
  have aux : ∀ j, avail (floor2 d b + low2 d E) (b.a + hi E) j → j ≤ 2*m →
      j < 2*m ∧ (b.area ∩ base E).card ≤ 1 ∧
      ∃ T ⊆ tops (insert b E), Tight T ∧ 2*T.card = d*j ∧ base (insert b E) ⊆ allP T := by
    intro j v y
    obtain ⟨i,k,vi,vk,e⟩ := splitIndex a2 a1 v
    obtain ⟨B,s,t,sz,vb⟩ := choices h vi
    obtain ⟨T,z,w,ts,vt⟩ := g.get k vk
    have ds := Disjoint.mono s z dis
    have inc := inter_subset_inter vb vt
    have eq : 2*(B.card+T.card)=d*j := by rw [mul_add,sz,ts,← mul_add,e]
    have bound := Nat.mul_le_mul_left d y
    rw [mul_left_comm d 2] at bound
    obtain ⟨f,sm,count⟩ := meetGlue a (s.trans h.sub) t (z.trans l) w ds (by omega) (join.mono inc)
    refine ⟨?_,(card_le_card inc).trans count,B ∪ T,?_,f,?_,?_⟩
    · by_contra! bad
      rw [show j = 2*m by omega,mul_left_comm] at eq
      omega
    · unfold tops;rw [biUnion_insert];exact union_subset_union s z
    · rw [card_union_of_disjoint ds,eq]
    · unfold base;rw [biUnion_insert]
      exact union_subset (vb.trans (allMono subset_union_left)) (vt.trans (allMono subset_union_right))
  have bound : b.a+hi E < m := by
    by_contra! bad
    exact (lt_irrefl (2*m)) (aux (2*m) ⟨lim,by omega,.inl (by omega)⟩ le_rfl).1
  have eq : hi (insert b E) = b.a + hi E := sum_insert n
  refine ⟨eq.symm ▸ bound,?_,?_⟩
  · have c := (aux (2*(b.a+hi E)) ⟨by omega,le_rfl,.inl (by omega)⟩ (by omega)).2.1
    have w := g.cost
    have y := card_union_add_card_inter b.area (base E)
    unfold volume base at *
    rw [sum_insert n,biUnion_insert,card_insert_of_notMem n]
    omega
  intro j e
  have le : low2 d (insert b E) = floor2 d b + low2 d E := sum_insert n
  rw [le,eq] at e
  exact (aux j e (e.2.1.trans (by omega))).2.2

theorem overlap (a : Adm (d*m) H) (ok : ∀ z ∈ I, Ready d m H z)
    (pw : (I : Set (Pack α)).PairwiseDisjoint Pack.B) :
    volume I ≤ (base I).card + I.card := by
  induction I using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl|n
    · simp [volume]
    obtain ⟨b,u,mx⟩ := exists_max_image D Pack.a n
    have h := ok b u
    let P := fun E : Finset (Pack α) => b ∈ E ∧ Bundle d m E
    have seed : P {b} := by
      refine ⟨by simp,?_⟩
      constructor
      · simpa [hi] using h.size
      · simp [volume,base]
      intro j v
      simp only [low2,hi,sum_singleton] at v
      simpa [tops,base] using choices h v
    obtain ⟨E,v,maxi⟩ := exists_max_image (D.powerset.filter P) card
      ⟨{b},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr u),seed⟩⟩
    obtain ⟨s,r,g⟩ := mem_filter.mp v
    have sub := mem_powerset.mp s
    have sep : Disjoint (base (D \ E)) (base E) := by
      apply disjoint_left.mpr
      intro p i j
      obtain ⟨z,q,y⟩ := mem_biUnion.mp i
      obtain ⟨l,o⟩ := mem_sdiff.mp q
      have lim : floor2 d z + low2 d E ≤ 2*m := by
        have less : low2 d (E.erase b) ≤ 2*hi (E.erase b) := by
          unfold hi;rw [mul_sum]
          exact sum_le_sum fun w x => (ok w (sub (mem_of_mem_erase x))).range.2
        have v1 : floor2 d b + low2 d (E.erase b) = low2 d E := add_sum_erase _ _ r
        have v2 : b.a + hi (E.erase b) = hi E := add_sum_erase _ Pack.a r
        have := mx z l
        have := g.bound
        have := (ok z l).range.1
        have := h.range.1
        omega
      have plus := addBundle a ok pw sub g l o ⟨p,mem_inter.mpr ⟨y,j⟩⟩ lim
      have f := maxi (insert z E) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset l sub),
        mem_insert_of_mem r,plus⟩)
      rw [card_insert_of_notMem o] at f
      omega
    have lt : D \ E ⊂ D := ⟨sdiff_subset,fun e => (mem_sdiff.mp (e u)).2 r⟩
    have x := ih _ lt (fun z m => ok z (mem_sdiff.mp m).1)
      (fun _ i _ j => pw (mem_sdiff.mp i).1 (mem_sdiff.mp j).1)
    have e : base D = base (D \ E) ∪ base E := by unfold base;rw [← union_biUnion,sdiff_union_of_subset sub]
    have c := g.cost
    have vv : volume (D \ E) + volume E = volume D := sum_sdiff sub
    have cc := card_sdiff_add_card_eq_card sub
    rw [e,card_union_of_disjoint sep]
    omega

end
end BES.Nine
end
