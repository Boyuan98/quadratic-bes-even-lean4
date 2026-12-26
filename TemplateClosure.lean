module
public import TypeA
public import Statement
public import External
@[expose] public section
/-! When the pair set in the packing theorem is the shadow, every
    finite admissible template of even parameter at least eight is linear. -/
namespace BES.Templates
open Finset Block TypeA External
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T : Fam α} {p e f : Finset α} {k d : ℕ}

/-- A fixed tight set to which no d edges can be added economically. -/
lemma blocked (a : Adm k G) (s : S ⊆ G) (t : Tight S)
    (l : S.card + d ≤ k)
    (ban : ∀ F ⊆ G, Tight F → F.card ≠ S.card+d) :
    Outside k d G S (G \ S) := by
  refine ⟨a,s,sdiff_subset,t,disjoint_sdiff_self_right,l,?_⟩
  intro T h r
  have v := union_subset s (h.trans sdiff_subset)
  have w := t.1.mono (subset_union_left (s₂:=T))
  have m := card_union_of_disjoint (Disjoint.mono_right h disjoint_sdiff_self_right)
  have x := (a.2 _ v w (by omega)).1
  have y := counts S T
  have z := card_sdiff_add_card_inter (V T) (V S)
  rw [inter_comm] at z
  have := t.2
  by_contra! bad
  exact ban _ v ⟨w,by omega⟩ (by omega)

lemma shadowStep (a : Adm k G) (s : S ⊆ G) (t : Tight S)
    (room : S.card < k) (m : p ∈ gaps S) (u : p ∈ shadow G) :
    ∃ T ⊆ G, Tight T ∧ T.card = S.card+1 ∧ (shadow T).card ≤ (shadow S).card+3 := by
  obtain ⟨c,e,h,v⟩ := sh.mp u
  obtain ⟨i,n⟩ := mem_sdiff.mp m
  have outside : e ∉ S := fun y => n (sh.mpr ⟨c,e,y,v⟩)
  have sep : Disjoint S {e} := by simpa using outside
  have b := singleton_subset_iff.mpr h
  have size := a.1 _ h
  have j : p ⊆ V S ∩ V {e} :=
    subset_inter (mem_powersetCard.mp i).1 (by rwa [singleV])
  have g := glue a s b t (singleT size) sep (by rw [card_singleton];omega)
    (c ▸ card_le_card j)
  refine ⟨_,union_subset s b,g.1,by rw [card_union_of_disjoint sep,card_singleton],?_⟩
  rw [shadowUnion]
  exact (card_union_le _ _).trans (by rw [singleShadow size])

lemma missing (t : Tight S) (l : 2 ≤ S.card) (b : (shadow S).card < 3*S.card) :
    0 < (gaps S).card ∧ (4 ≤ S.card → S.card ≤ (gaps S).card) := by
  have u : shadow S ⊆ (V S).powersetCard 2 := filter_subset _ _
  have e := card_sdiff_add_card_eq_card u
  rw [card_powersetCard,t.2,Nat.choose_two_right] at e
  change (gaps S).card + _ = _ at e
  have i : (S.card+2)*(S.card+2-1) = S.card*S.card+3*S.card+2 := by
    rw [show S.card+2-1=S.card+1 by omega];ring
  constructor
  · by_cases q : S.card=2
    · rw [q] at b e
      omega
    have z := Nat.mul_le_mul_right S.card (show 3 ≤ S.card by omega)
    omega
  intro k
  by_cases q : S.card=4
  · rw [q] at b e ⊢
    omega
  have y := Nat.mul_le_mul_right S.card (show 5 ≤ S.card by omega)
  omega

lemma noRepeatedPair (a : Adm k G) (hk : 8 ≤ k) (ev : Even k)
    (all : pairs G (k/2) ⊆ shadow G)
    (x : e ∈ G) (y : f ∈ G) (n : e ≠ f)
    (c : p.card = 2) (u : p ⊆ e) (v : p ⊆ f) : False := by
  let P := fun B : Fam α => Tight B ∧ 2 ≤ B.card ∧ B.card ≤ k/2 ∧ (shadow B).card < 3*B.card
  have t := diamond a x y n (by omega) c u v
  have inc : ({e,f} : Fam α) ⊆ G := insert_subset x (singleton_subset_iff.mpr y)
  have two := card_pair n
  have l := (branchCount a (shortBranch a inc t (.inr two)) inc (by omega)).2.1
  obtain ⟨S,s,⟨tight,low,cap,short⟩,mx⟩ := largest P
    ⟨{e,f},inc,t,two.ge,by omega,by omega⟩
  have covers : ∀ p ∈ gaps S, p ∈ shadow G := by
    intro q m
    obtain ⟨i,cq⟩ := mem_powersetCard.mp (mem_sdiff.mp m).1
    exact all (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨i.trans (monoV s),cq⟩,
      _,cap,cq,S,s,tight,rfl,i⟩)
  obtain ⟨l1,l2⟩ := missing tight low short
  have size : S.card = k/2 := by
    by_contra n
    obtain ⟨q,m⟩ := card_pos.mp l1
    obtain ⟨T,j,h,w,b⟩ := shadowStep a s tight (by omega) m (covers _ m)
    have := mx _ j ⟨h,by omega,by omega,by omega⟩
    omega
  obtain ⟨i,r⟩ := ev
  have o := blocked (d:=S.card) a s tight (by omega) (by
    intro B h b eq
    have := (a.2 _ h b.1 (by omega)).2 (by omega)
    have := b.2
    omega)
  have count := hitBound o (show 1 < S.card by omega) (mul_one _)
  have inc : gaps S ⊆ hit S (G \ S) 1 := by
    intro q m
    obtain ⟨cq,e,z,j⟩ := sh.mp (covers q m)
    have i : e ∉ S := fun r => (mem_sdiff.mp m).2 (sh.mpr ⟨cq,e,r,j⟩)
    exact mem_filter.mpr ⟨(mem_sdiff.mp m).1,cq,{e},singleton_subset_iff.mpr
      (mem_sdiff.mpr ⟨z,i⟩),singleT (a.1 _ z),card_singleton e,by rwa [singleV]⟩
  exact count.not_ge ((l2 (by omega)).trans (card_le_card inc))

theorem closedShadow (a : Adm k G) (hk : 8 ≤ k) (ev : Even k)
    (all : pairs G (k/2) ⊆ shadow G) : (shadow G).card = 3*G.card := by
  have pw : (G : Set (Finset α)).PairwiseDisjoint (fun e => shadow {e}) := by
    intro e x f y n
    apply disjoint_left.mpr
    intro p i j
    obtain ⟨c,_,q,u⟩ := sh.mp i
    obtain ⟨_,_,r,v⟩ := sh.mp j
    rw [mem_singleton] at q r
    subst_vars
    exact noRepeatedPair a hk ev all x y n c u v
  have eq : G.biUnion (fun e => shadow {e}) = shadow G := by
    ext p
    simp [sh]
    grind
  rw [← eq,card_biUnion pw,sum_congr rfl (show ∀ e ∈ G, (shadow {e}).card = 3 from
    fun _ h => singleShadow (a.1 _ h)),sum_const,smul_eq_mul,mul_comm]

/-- The strict forest bound if the ambient vertex set is nonempty.
    All edges have at least two endpoints. -/
lemma strictForest {ι : Type} [DecidableEq ι] {I : Finset ι} {M : ι → Fam α}
    (h : Forest I M) (W : Fam α) (pos : W.Nonempty) (sub : ∀ i ∈ I, M i ⊆ W)
    (big : ∀ i ∈ I, 2 ≤ (M i).card) : I.card < W.card := by
  induction I using Finset.strongInductionOn generalizing W with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|ne
    · simpa using card_pos.mpr pos
    have l := h I Subset.rfl ne
    unfold Core at l
    push Not at l
    obtain ⟨i,hi,p,hp,only⟩ := l
    have f : Forest (I.erase i) M := fun J u => h J (u.trans (erase_subset _ _))
    have b : ∀ j ∈ I.erase i, M j ⊆ W.erase p := by
      intro j hj q hq
      obtain ⟨d,m⟩ := mem_erase.mp hj
      exact mem_erase.mpr ⟨fun e => only j m d (e ▸ hq),sub j m hq⟩
    have z := (big i hi).trans (card_le_card (sub i hi))
    have u : (W.erase p).Nonempty := card_pos.mp (by rw [card_erase_of_mem (sub i hi hp)];omega)
    have r := ih _ (erase_ssubset hi) f _ u b (fun j y => big j (mem_of_mem_erase y))
    rw [card_erase_of_mem hi,card_erase_of_mem (sub i hi hp)] at r
    omega

end
end BES.Templates
end
