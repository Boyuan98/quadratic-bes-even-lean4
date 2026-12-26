module
public import SevenScore
@[expose] public section
namespace BES.Seven
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k : ℕ}

def centers (F : Fam α) := F.powerset.filter (fun T => Tight T ∧ T.card = 3)
lemma center (s : Box G S 3) (h : S ⊆ F) : S ∈ centers F :=
  mem_filter.mpr ⟨mem_powerset.mpr h,s.t,s.c⟩
lemma uncenter (f : Box G F 5) (h : S ∈ centers F) : Box G S 3 ∧ S ⊆ F := by
  obtain ⟨m,t,c⟩ := mem_filter.mp h
  exact ⟨⟨(mem_powerset.mp m).trans f.sub,t,c⟩,mem_powerset.mp m⟩

lemma triUnion (a : Clean G) (s : Box G S 3) (t : Box G T 3) (n : S ≠ T)
    (g : ¬ Disjoint S T) : Box G (S ∪ T) 5 := by
  have u := (Box.over a.a s t (by decide) g).2.1
  have v := union_subset s.sub t.sub
  have m := (a.ban _ v u).1
  have y := card_union_add_card_inter S T
  have z := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp g)
  have l : S.card < (S ∪ T).card := by
    apply card_lt_card
    exact ⟨subset_union_left,fun h => n (eq_of_subset_of_card_le (subset_union_right.trans h)
      (by rw [s.c,t.c])).symm⟩
  exact ⟨v,u,by rw [s.c,t.c] at y; rw [s.c] at l;omega⟩

lemma fill (a : Clean G) (f : Box G F 5) (h : S ∈ centers F) (g : T ∈ centers F)
    (n : S ≠ T) : S ∪ T = F := by
  obtain ⟨s,x⟩ := uncenter f h
  obtain ⟨t,y⟩ := uncenter f g
  have u := union_subset x y
  have v := card_le_card u
  have d : ¬ Disjoint S T := by
    intro dis
    rw [card_union_of_disjoint dis,s.c,t.c,f.c] at v
    omega
  exact eq_of_subset_of_card_le u (by rw [f.c,(triUnion a s t n d).c])

lemma twoCenters (a : Clean G) (f : Box G F 5) (h : S ∈ centers F) (g : T ∈ centers F)
    (n : S ≠ T) : centers F = {S,T} := by
  have eq := fill a f h g n
  ext A
  simp only [mem_insert,mem_singleton]
  refine ⟨fun u => ?_,by rintro (rfl|rfl) <;> assumption⟩
  by_contra! bad
  have v := fill a f u h bad.1
  have w := fill a f u g bad.2
  have z := card_union_add_card_inter A S
  have y := card_union_add_card_inter A T
  rw [v,f.c,(uncenter f u).1.c,(uncenter f h).1.c] at z
  rw [w,f.c,(uncenter f u).1.c,(uncenter f g).1.c] at y
  have l := card_union_le (A ∩ S) (A ∩ T)
  rw [← inter_union_distrib_left,eq,inter_eq_left.mpr (uncenter f u).2,(uncenter f u).1.c] at l
  omega

lemma twoLocks (a : Clean G) (f : Box G F 5) (h : S ∈ centers F) (g : T ∈ centers F)
    (n : S ≠ T) : 4 ≤ (locks F).card := by
  obtain ⟨s,x⟩ := uncenter f h
  obtain ⟨t,y⟩ := uncenter f g
  have eq := fill a f h g n
  have z := card_union_add_card_inter S T
  rw [eq,f.c,s.c,t.c] at z
  obtain ⟨e,he⟩ := card_eq_one.mp (show (S ∩ T).card = 1 by omega)
  have u : ({e} : Fam α) ⊆ S := he ▸ inter_subset_left (s₂:=T)
  have v : ({e} : Fam α) ⊆ T := he ▸ inter_subset_right (s₁:=S)
  have b : Box G {e} 1 := ⟨u.trans s.sub,singleT (a.a.1 _ (s.sub (singleton_subset_iff.mp u))),card_singleton _⟩
  have l := card_le_card (subset_inter (allMono u) (allMono v))
  rw [b.count] at l
  have c := card_union_add_card_inter (allP S) (allP T)
  rw [s.count,t.count] at c
  have inc : allP F \ (allP S ∪ allP T) ⊆ locks F := by
    intro p m
    obtain ⟨i,o⟩ := mem_sdiff.mp m
    refine mem_filter.mpr ⟨i,?_⟩
    intro A r ta vp
    have ap : p ∈ allP A := mem_powersetCard.mpr ⟨vp,(mem_powersetCard.mp i).2⟩
    by_contra bad
    have lt := card_lt_card (show A ⊂ F from ⟨r,bad⟩)
    rw [f.c] at lt
    have m4 := (a.ban A (r.trans f.sub) ta).1
    have ns : ¬ A ⊆ S := fun w => o (mem_union_left _ (allMono w ap))
    have nt : ¬ A ⊆ T := fun w => o (mem_union_right _ (allMono w ap))
    by_cases tr : A.card = 3
    · have m := center (show Box G A 3 from ⟨r.trans f.sub,ta,tr⟩) r
      rw [twoCenters a f h g n,mem_insert,mem_singleton] at m
      rcases m with rfl|rfl
      · exact ns Subset.rfl
      · exact nt Subset.rfl
    have meet : ¬ Disjoint A S := by
      intro d
      apply nt
      intro e he
      exact (mem_union.mp (show e ∈ S ∪ T by rw [eq]; exact r he)).resolve_left
        (disjoint_left.mp d he)
    have w := (Box.over a.a (show Box G A A.card from ⟨r.trans f.sub,ta,rfl⟩) s (by omega) meet).2.1
    have m := (a.ban _ (union_subset (r.trans f.sub) s.sub) w).1
    have lo := card_lt_card (show S ⊂ A ∪ S from ⟨subset_union_right,fun v => ns (subset_union_left.trans v)⟩)
    have hi := card_union_add_card_inter A S
    have pos := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp meet)
    rw [s.c] at lo hi
    omega
  have m := card_le_card inc
  rw [card_sdiff_of_subset (union_subset (allMono x) (allMono y)),f.count] at m
  norm_num [Nat.choose] at l c m
  omega

lemma secondary (a : Clean G) (s : Box G S 3) (d : Box G D 2)
    (dis : Disjoint S D) (x : p ∈ locks S) (y : p ∈ allP D) :
    centers (S ∪ D) = {S} ∧ 6 ≤ (locks (S ∪ D)).card := by
  obtain ⟨f,_,eq⟩ := Box.add a.a s d dis (by decide) (lock x) y
  have pc := (mem_powersetCard.mp y).2
  have sep : ∀ A ⊆ S ∪ D, Tight A → ¬ A ⊆ S → ¬ A ⊆ D → S ∪ D ⊆ A := by
    intro A h t ns nd
    obtain ⟨b,c,u,v⟩ := splitTight a.a s.sub d.sub s.t d.t (by rw [f.c];decide)
      eq pc h t ns nd
    have i := ((mem_filter.mp x).2 _ inter_subset_right b u).trans inter_subset_left
    have r : D ⊆ A := by
      by_contra bad
      have lt := card_lt_card (show A ∩ D ⊂ D from ⟨inter_subset_right,fun j => bad (j.trans inter_subset_left)⟩)
      have z := card_lt_card (show S ⊂ A from ⟨i,ns⟩)
      have l : A ⊆ S ∪ (A ∩ D) := by
        intro e m
        exact (mem_union.mp (h m)).elim (mem_union_left _) (fun w => mem_union_right _ (mem_inter.mpr ⟨m,w⟩))
      have hi := (card_le_card l).trans (card_union_le _ _)
      have := (a.ban A (h.trans f.sub) t).1
      rw [d.c] at lt
      rw [s.c] at hi z
      omega
    exact union_subset i r
  constructor
  · apply Subset.antisymm _ (singleton_subset_iff.mpr (center s subset_union_left))
    intro A m
    obtain ⟨b,h⟩ := uncenter f m
    rw [mem_singleton]
    by_contra n
    have := card_le_card (sep A h b.t (fun v => n (eq_of_subset_of_card_le v (by rw [s.c,b.c])))
      (fun v => by have := card_le_card v;rw [b.c,d.c] at this;omega))
    rw [f.c,b.c] at this
    omega
  have inc : allP (S ∪ D) \ (allP S ∪ allP D) ⊆ locks (S ∪ D) := by
    intro q m
    obtain ⟨i,o⟩ := mem_sdiff.mp m
    refine mem_filter.mpr ⟨i,?_⟩
    intro A h t v
    have ap : q ∈ allP A := mem_powersetCard.mpr ⟨v,(mem_powersetCard.mp i).2⟩
    exact sep A h t (fun w => o (mem_union_left _ (allMono w ap)))
      (fun w => o (mem_union_right _ (allMono w ap)))
  have m := card_le_card inc
  rw [card_sdiff_of_subset (union_subset (allMono subset_union_left) (allMono subset_union_right)),f.count] at m
  have c := card_union_add_card_inter (allP S) (allP D)
  rw [s.count,d.count] at c
  have l := card_pos.mpr (show (allP S ∩ allP D).Nonempty from ⟨_,mem_inter.mpr ⟨lock x,y⟩⟩)
  norm_num [Nat.choose] at c m
  omega

end
end BES.Seven
end
