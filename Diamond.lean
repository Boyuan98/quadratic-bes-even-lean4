module
public import Seeds
@[expose] public section
namespace BES.Diamond
open Finset Seeds Block
open scoped Classical
variable {E J W S A T : System} {p X : Finset ℕ} {r k : ℕ}

structure Good (E J : System) : Prop where
  tr : Triple E
  pairs : J ⊆ (V E).powersetCard 2
  sparse : ∀ S ⊆ E, S.Nonempty → S.card+2 ≤ (V S).card
  odd : ∀ S ⊆ E, Tight S → 3 ≤ S.card → S.card % 2 = 1
  paid : ∀ S ⊆ E, Tight S → S.card ≤ 2 → (V S).powersetCard 2 ⊆ J
  balance : J.card + 1 = 3*E.card
  base : V E3 ⊆ V E

structure Add (E J W : System) (p X : Finset ℕ) : Prop where
  size : W.card = 2
  tr : Triple W
  pc : p.card = 2
  pin : p ⊆ V E
  free : p ∉ J
  xc : X.card = 2
  fresh : Disjoint (V E) X
  support : V W = p ∪ X
  both : ∀ e ∈ W, X ⊆ e

noncomputable def reserve (J W : System) := J ∪ (V W).powersetCard 2

theorem seed : Good E3 J3 := by
  have u := sound (k := 3) three.1 (by rw [three.2.1];decide)
  have c := three.2.1
  refine ⟨u.triple,?_,?_,?_,?_,by rw [c,three.2.2],Subset.rfl⟩
  · intro p hp
    exact mem_powersetCard.mpr ⟨(u.pair p hp).2,(u.pair p hp).1⟩
  · exact fun S h n => u.sparse _ h n ((card_le_card h).trans c.le)
  · intro S h _ s; have := card_le_card h; omega
  · exact fun S h n l => u.paid _ h n (by omega) l

theorem make (pc : p.card = 2) (pin : p ⊆ V E) (free : p ∉ J) :
    ∃ W X, Add E J W p X := by
  obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp pc
  let n := (V E).sup id
  let Y : Finset ℕ := {n+1,n+2}
  have lim : ∀ i ∈ V E, i ≤ n := fun _ h => Finset.le_sup (f:=id) h
  have a := lim u (pin (by simp))
  have b := lim v (pin (by simp))
  have d : Disjoint (V E) Y := by
    apply disjoint_left.mpr
    intro i h m
    have := lim i h
    simp [Y] at m
    omega
  have uo : u ∉ Y := by simp [Y]; omega
  have vo : v ∉ Y := by simp [Y]; omega
  have y : Y.card = 2 := by simp [Y]
  have z : insert u Y ≠ insert v Y := by
    intro h
    have m : u ∈ insert v Y := h ▸ mem_insert_self _ _
    simp [ne,uo] at m
  refine ⟨{insert u Y,insert v Y},Y,?_⟩
  constructor
  · simp [z]
  · intro e he
    simp at he
    rcases he with rfl|rfl <;> simp [uo,vo,y]
  · exact pc
  · exact pin
  · exact free
  · exact y
  · exact d
  · rw [twoV]; ext i; simp; tauto
  · intro e h; simp at h; rcases h with rfl|rfl <;> exact subset_insert _ _

lemma sep (d : Add E J W p X) : Disjoint E W := by
  apply disjoint_left.mpr
  intro e he hw
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by rw [d.xc];decide)
  exact disjoint_left.mp d.fresh (edgeV he (d.both _ hw hx)) hx

lemma four (d : Add E J W p X) : (V W).card = 4 := by
  rw [d.support,card_union_of_disjoint (Disjoint.mono_left d.pin d.fresh),d.pc,d.xc]

lemma spend (g : Good E J) (d : Add E J W p X) :
    Disjoint J ((V W).powersetCard 2) := by
  apply disjoint_left.mpr
  intro q h m
  obtain ⟨u,c⟩ := mem_powersetCard.mp (g.pairs h)
  have l := (mem_powersetCard.mp m).1
  rw [d.support] at l
  have v : q ⊆ p := fun _ hx => (mem_union.mp (l hx)).resolve_right
    (disjoint_left.mp d.fresh (u hx))
  have eq := eq_of_subset_of_card_le v (by rw [c,d.pc])
  exact d.free (eq ▸ h)

lemma split (d : Add E J W p X) (s : S ⊆ E ∪ W) (l : ¬ S ⊆ E) (m : ¬ S ⊆ W) :
    ∃ A ⊆ E, ∃ T ⊆ W, A.Nonempty ∧ T.Nonempty ∧ S = A ∪ T ∧
      S.card = A.card + T.card ∧ V A ∪ X ⊆ V S ∧ (V A ∪ X).card = (V A).card + 2 := by
  have e : (S ∩ E).Nonempty := by
    by_contra bad
    exact m (fun i hi => (mem_union.mp (s hi)).resolve_left
      (fun h => bad ⟨i,mem_inter.mpr ⟨hi,h⟩⟩))
  have w : (S ∩ W).Nonempty := by
    by_contra bad
    exact l (fun i hi => (mem_union.mp (s hi)).resolve_right
      (fun h => bad ⟨i,mem_inter.mpr ⟨hi,h⟩⟩))
  have eq : S = S ∩ E ∪ S ∩ W := by
    ext i
    simp only [mem_union,mem_inter]
    have r : i ∈ S → i ∈ E ∨ i ∈ W := fun hi => mem_union.mp (s hi)
    grind
  have dis := Disjoint.mono (show S ∩ E ⊆ E from inter_subset_right)
    (show S ∩ W ⊆ W from inter_subset_right) (sep d)
  refine ⟨_,inter_subset_right,_,inter_subset_right,e,w,eq,?_,?_,?_⟩
  · exact (congrArg card eq).trans (card_union_of_disjoint dis)
  · obtain ⟨f,hf⟩ := w
    exact union_subset (monoV inter_subset_left)
      ((d.both _ (mem_inter.mp hf).2).trans (edgeV (mem_inter.mp hf).1))
  · rw [card_union_of_disjoint (Disjoint.mono_left (monoV inter_subset_right) d.fresh),d.xc]

lemma mixed (g : Good E J) (d : Add E J W p X)
    (s : S ⊆ E ∪ W) (l : ¬ S ⊆ E) (m : ¬ S ⊆ W) (t : Tight S) :
    ∃ A ⊆ E, Tight A ∧ 3 ≤ A.card ∧ S = A ∪ W ∧ S.card = A.card + 2 ∧
      p ⊆ V A ∧ V S = V A ∪ X := by
  obtain ⟨A,h,T,u,e,_,eq,c,v,cv⟩ := split d s l m
  have b := card_le_card v
  have z := g.sparse A h e
  have n := card_le_card u
  have y := d.size
  have a := t.2
  have tw := eq_of_subset_of_card_le u (by omega)
  subst T
  have ta : Tight A := ⟨e,by omega⟩
  have ve := eq_of_subset_of_card_le v (by omega)
  have w : V W ⊆ V S := monoV (by rw [eq];exact subset_union_right)
  rw [d.support,← ve] at w
  have pp : p ⊆ V A := fun _ hx => (mem_union.mp (w (mem_union_left _ hx))).resolve_right
    (disjoint_left.mp d.fresh (d.pin hx))
  have big : 3 ≤ A.card := by
    by_contra! small
    exact d.free (g.paid A h ta (by omega) (mem_powersetCard.mpr ⟨pp,d.pc⟩))
  exact ⟨A,h,ta,big,eq,by omega,pp,ve.symm⟩


lemma pairsMono (h : A ⊆ E) : (V A).powersetCard 2 ⊆ (V E).powersetCard 2 := by
  intro q m
  obtain ⟨u,c⟩ := mem_powersetCard.mp m
  exact mem_powersetCard.mpr ⟨u.trans (monoV h),c⟩

theorem preserve (g : Good E J) (d : Add E J W p X) : Good (E ∪ W) (reserve J W) := by
  have n := d.size
  refine ⟨?_,union_subset (g.pairs.trans (pairsMono subset_union_left))
    (pairsMono subset_union_right),?_,?_,?_,?_,g.base.trans (monoV subset_union_left)⟩
  · intro e h
    exact (mem_union.mp h).elim (g.tr e) (d.tr e)
  · intro S s ne
    by_cases l : S ⊆ E
    · exact g.sparse S l ne
    by_cases m : S ⊆ W
    · have h := card_le_card m
      have b := card_pos.mpr ne
      by_cases large : W.card ≤ S.card
      · have e := eq_of_subset_of_card_le m large
        rw [e,four d,n]
      obtain ⟨e,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
      rw [card_singleton,singleV,d.tr e (singleton_subset_iff.mp m)]
    obtain ⟨A,h,T,u,e,_,_,c,v,cv⟩ := split d s l m
    have x := g.sparse A h e
    have y := card_le_card u
    have w := card_le_card v
    omega
  · intro S s t b
    by_cases l : S ⊆ E
    · exact g.odd _ l t b
    by_cases m : S ⊆ W
    · have := card_le_card m; omega
    obtain ⟨A,h,ta,big,_,c,_⟩ := mixed g d s l m t
    have := g.odd _ h ta big
    omega
  · intro S s t b
    by_cases l : S ⊆ E
    · exact (g.paid S l t b).trans subset_union_left
    by_cases m : S ⊆ W
    · exact (pairsMono m).trans subset_union_right
    obtain ⟨A,_,_,big,_,c,_⟩ := mixed g d s l m t
    omega
  · unfold reserve
    rw [card_union_of_disjoint (spend g d),card_powersetCard,four d,
      show Nat.choose 4 2 = 6 by decide,card_union_of_disjoint (sep d)]
    have := g.balance
    omega

-- Small tight sets, excluding single triples and isolated diamonds.
noncomputable def zone (E : System) (r : ℕ) :=
  (E.powerset.filter (fun A => Tight A ∧ 3 ≤ A.card ∧ A.card ≤ r)).biUnion V

lemma inZone {i : ℕ} : i ∈ zone E r ↔ ∃ A ⊆ E, Tight A ∧ 3 ≤ A.card ∧ A.card ≤ r ∧ i ∈ V A := by
  simp only [zone,mem_biUnion,mem_filter,mem_powerset]
  grind

lemma zoneMono (s : E ⊆ T) : zone E r ⊆ zone T r := by
  intro i hi
  obtain ⟨A,h,t,b,l,v⟩ := inZone.mp hi
  exact inZone.mpr ⟨A,h.trans s,t,b,l,v⟩

noncomputable def used (E J : System) (r : ℕ) := (zone E r).powersetCard 2 ∩ J
lemma usedMono (_d : Add E J W p X) : used E J r ⊆ used (E ∪ W) (reserve J W) r := by
  intro q h
  obtain ⟨l,j⟩ := mem_inter.mp h
  obtain ⟨v,c⟩ := mem_powersetCard.mp l
  exact mem_inter.mpr ⟨mem_powersetCard.mpr
    ⟨v.trans (zoneMono subset_union_left),c⟩,mem_union_left _ j⟩

lemma charge (d : Add E J W p X) (v : p ⊆ zone E r) :
    (used E J r).card + 1 ≤ (used (E ∪ W) (reserve J W) r).card := by
  have n : p ∉ used E J r := fun h => d.free (mem_inter.mp h).2
  have h : p ∈ used (E ∪ W) (reserve J W) r := by
    have u : p ⊆ V W := by rw [d.support]; exact subset_union_left
    exact mem_inter.mpr ⟨mem_powersetCard.mpr ⟨v.trans (zoneMono subset_union_left),d.pc⟩,
      mem_union_right _ (mem_powersetCard.mpr ⟨u,d.pc⟩)⟩
  exact card_lt_card ⟨usedMono d,fun rev => n (rev h)⟩

lemma zoneChange (g : Good E J) (d : Add E J W p X) :
    zone (E ∪ W) (r+2) ⊆ zone E (r+2) ∨
      (p ⊆ zone E r ∧ zone (E ∪ W) (r+2) ⊆ zone E (r+2) ∪ X) := by
  have step : ∀ i ∈ zone (E ∪ W) (r+2), i ∈ zone E (r+2) ∨ (i ∈ X ∧ p ⊆ zone E r) := by
    intro i hi
    obtain ⟨S,s,t,b,u,v⟩ := inZone.mp hi
    by_cases l : S ⊆ E
    · exact .inl (inZone.mpr ⟨S,l,t,b,u,v⟩)
    have m : ¬ S ⊆ W := by intro h; have := card_le_card h; have := d.size; omega
    obtain ⟨A,h,ta,big,_,c,pp,e⟩ := mixed g d s l m t
    rw [e] at v
    rcases mem_union.mp v with y|y
    · exact .inl (inZone.mpr ⟨A,h,ta,big,by omega,y⟩)
    · exact .inr ⟨y,fun j hj => inZone.mpr ⟨A,h,ta,big,by omega,pp hj⟩⟩
  by_cases s : p ⊆ zone E r
  · exact .inr ⟨s,fun i h => mem_union.mpr ((step i h).imp_right And.left)⟩
  · exact .inl (fun i h => (step i h).resolve_right (fun x => s x.2))


-- Each pair can be charged at most once. The charge at height r controls
-- all new vertices in tight sets of height r+2.
structure Stage (r : ℕ) (E J : System) : Prop extends Good E J where
  vertices : ∀ m, (zone E (m+2)).card ≤ 5 + 2*(used E J m).card
  budget : E.card ≤ 3 + 2*(used E J r).card
  nonempty : E.Nonempty

lemma beginStage (r : ℕ) : Stage r E3 J3 := by
  refine ⟨seed,?_,by rw [three.2.1];omega,card_pos.mp (by rw [three.2.1];decide)⟩
  intro m
  have sub : zone E3 (m+2) ⊆ V E3 := by
    intro i hi
    obtain ⟨A,h,_,_,_,w⟩ := inZone.mp hi
    exact monoV h w
  have l := card_le_card sub
  have y : (V E3).card = 5 := by decide +kernel
  omega

lemma advance (s : Stage r E J) (d : Add E J W p X) (v : p ⊆ zone E r) :
    Stage r (E ∪ W) (reserve J W) := by
  refine ⟨preserve s.toGood d,?_,?_,s.nonempty.mono subset_union_left⟩
  · intro m
    have old := s.vertices m
    rcases zoneChange (r := m) s.toGood d with h|⟨l,h⟩
    · have b := card_le_card h
      have c := card_le_card (usedMono (r:=m) d)
      omega
    · have b := (card_le_card h).trans (card_union_le _ _)
      have z := charge d l
      have xc := d.xc
      omega
  · rw [card_union_of_disjoint (sep d),d.size]
    have z := charge d v
    have l := s.budget
    omega

def cap : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | m+2 => 5 + 2*(cap m).choose 2

lemma limit (s : Stage r E J) (m : ℕ) : (zone E m).card ≤ cap m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases z : m < 2
    · have e : zone E m = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i h
        obtain ⟨_,_,_,a,b,_⟩ := inZone.mp h
        omega
      rw [e,card_empty]; omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
    rw [Nat.add_comm 2,cap]
    have a := ih n (by omega)
    have b := s.vertices n
    have l := card_le_card (show used E J n ⊆ (zone E n).powersetCard 2 from inter_subset_left)
    rw [card_powersetCard] at l
    have c := Nat.choose_le_choose 2 a
    omega

def maxEdges (r : ℕ) := 3 + 2*(cap r).choose 2

lemma sizeLimit (s : Stage r E J) : E.card ≤ maxEdges r := by
  have l := card_le_card (show used E J r ⊆ (zone E r).powersetCard 2 from inter_subset_left)
  rw [card_powersetCard] at l
  have b := s.budget
  have c := Nat.choose_le_choose 2 (limit s r)
  unfold maxEdges
  omega

theorem finish {E J : System} (s : Stage r E J) :
    ∃ F L, Stage r F L ∧ pairs F r ⊆ L := by
  by_cases ok : pairs E r ⊆ J
  · exact ⟨E,J,s,ok⟩
  obtain ⟨p,m,n⟩ := not_subset.mp ok
  obtain ⟨_,j,b,c,A,h,t,e,u⟩ := mem_filter.mp m
  have big : 3 ≤ A.card := by
    by_contra! l
    exact n (s.paid A h t (by omega) (mem_powersetCard.mpr ⟨u,c⟩))
  have v : p ⊆ zone E r := fun i hi => inZone.mpr ⟨A,h,t,big,by omega,u hi⟩
  obtain ⟨W,X,d⟩ := make c (u.trans (monoV h)) n
  have next := advance s d v
  exact finish next
termination_by maxEdges r - E.card
decreasing_by
  have l := sizeLimit next
  have h := card_union_of_disjoint (sep d)
  have w := d.size
  omega

theorem evenAdmissible (g : Good E J) (hk : 4 ≤ k) (ev : Even k) : Adm k E := by
  refine ⟨g.tr,fun S h n _ => ⟨g.sparse S h n,?_⟩⟩
  intro e
  by_contra! bad
  have l := g.sparse S h n
  have o := g.odd S h ⟨n,by omega⟩ (by omega)
  obtain ⟨m,u⟩ := ev
  omega

-- Unconditional finite construction. No packing theorem is used here.
theorem construction (hk : 4 ≤ k) (ev : Even k) :
    ∃ F L : System, Adm k F ∧ F.Nonempty ∧ pairs F (k/2) ⊆ L ∧
      L.card + 1 = 3*F.card ∧ F.card ≤ maxEdges (k/2) := by
  obtain ⟨F,L,s,v⟩ := finish (beginStage (k/2))
  exact ⟨F,L,evenAdmissible s.toGood hk ev,s.nonempty,v,s.balance,sizeLimit s⟩

open Filter
theorem strictLower (hk : 4 ≤ k) (ev : Even k) (pack : Packing k) :
    (1:ℝ)/6 < limsup (admDensity k) atTop := by
  obtain ⟨F,L,a,n,h,b,_⟩ := construction hk ev
  have p : (0 : ℝ) < (pairs F (k/2)).card := by exact_mod_cast nonemptyPairs (by omega) a n
  have l := card_le_card h
  have q : ((pairs F (k/2)).card : ℝ) < 3*(F.card : ℝ) := by
    exact_mod_cast (show (pairs F (k/2)).card < 3*F.card by omega)
  apply lt_of_lt_of_le _ (pack _ a n)
  rw [div_lt_div_iff₀ (by norm_num : (0:ℝ)<6) (by linarith : (0:ℝ)<2*(pairs F (k/2)).card)]
  linarith
#print axioms seed
#print axioms mixed
#print axioms preserve
#print axioms advance
#print axioms limit
#print axioms finish
#print axioms construction
#print axioms strictLower
end BES.Diamond
end
