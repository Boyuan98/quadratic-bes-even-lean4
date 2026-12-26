module
public import RevisionComponents
public import RevisionSample
public import PaperSeed
public import PackAll
@[expose] public section

/-! The same lift covers the even cases, packing and the odd diamond.
    For d dividing 2 it allows β = 1.
    The proof controls the number of sampled pairs by their fibres,
    and uses connectivity of the graph of repeated pairs. -/
namespace BES.Revision.Sampling
open Finset Filter Topology Seeds Construct
open scoped Classical
noncomputable section
variable {k d β : ℕ} {F P : System}

section
variable {α : Type} [DecidableEq α] {I : Finset α} {E L : α → System} {S : System}

lemma inside (b : Batch k d β I E L) (hk : 2 ≤ k) (hb : 2 ≤ β ∨ (1 ≤ β ∧ d ∣ 2))
    (s : S ⊆ I.biUnion E) (tight : Tight S) (l : S.card ≤ k) :
    (3 ≤ S.card → d ∣ S.card) ∧
    (S.card ≤ 2*β+1 → ∃ i ∈ I, S ⊆ E i) := by
  obtain ⟨J,u,A,ne,sz,eq,c,a,t,keep⟩ := (b.pile.localize hk s tight.1 l).2 tight
  by_cases w : J.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp w
    rw [singleton_biUnion] at eq
    subst S
    have h := mem_singleton_self i
    exact ⟨(b.seed i (u h)).divides _ (a i h).1 tight l,fun _ => ⟨i,u h,(a i h).1⟩⟩
  have thin : Thin (verts E) J :=
    fun K v z => b.thin _ (v.trans u) z ((card_le_card v).trans (sz.trans l))
  have two : 2 ≤ J.card := by have := card_pos.mpr ne; omega
  have many := b.count _ u two (sz.trans l) t
  have f : Fits (verts E) (unpaid E L) J := fun _ _ => sdiff_subset
  have big : ∀ i ∈ J, β + 1 ≤ (A i).card := by
    intro i h
    obtain ⟨p,m,z⟩ := eachShares f thin two many h
    obtain ⟨j,g,o⟩ := mem_biUnion.mp z
    have q := mem_of_mem_erase g
    obtain ⟨sub,pc⟩ := mem_powersetCard.mp (f i h m)
    have sub' := (mem_powersetCard.mp (f j q o)).1
    have meet : p ⊆ verts E i ∩ (J.erase i).biUnion (verts E) :=
      subset_inter sub (fun _ e => mem_biUnion.mpr ⟨j,g,sub' e⟩)
    have z' := keep i h
    by_contra! bad
    exact (mem_sdiff.mp m).2 ((b.seed i (u h)).paid _ (a i h).1 (a i h).2.1
      (a i h).2.2 (by omega) (mem_powersetCard.mpr ⟨meet.trans z',pc⟩))
  constructor
  · intro _
    rw [c]
    apply Finset.dvd_sum
    intro i h
    have x := big i h
    by_cases r : 3 ≤ (A i).card
    · exact (b.seed i (u h)).divides _ (a i h).1 (a i h).2.1 (a i h).2.2 r
    obtain ⟨y,z⟩ := hb.resolve_left (by omega)
    rw [show (A i).card = 2 by omega]
    exact z
  intro low
  have x := sum_le_sum big
  rw [sum_const,smul_eq_mul] at x
  have q := Nat.mul_le_mul_right (β+1) two
  unfold vol at c
  omega

lemma analyze (b : Batch k d β I E L) (hk : 2 ≤ k) (hb : 2 ≤ β ∨ (1 ≤ β ∧ d ∣ 2))
    (s : S ⊆ I.biUnion E) (n : S.Nonempty) (l : S.card ≤ k) :
    S.card + 2 ≤ (V S).card ∧ (Tight S →
      (3 ≤ S.card → d ∣ S.card) ∧
      (S.card ≤ 2*β+1 → (V S).powersetCard 2 ⊆ I.biUnion (shadowAll E))) := by
  refine ⟨(b.pile.localize hk s n l).1,fun tight => ?_⟩
  obtain ⟨u,v⟩ := inside b hk hb s tight l
  refine ⟨u,fun q p m => ?_⟩
  obtain ⟨i,h,z⟩ := v q
  obtain ⟨sub,pc⟩ := mem_powersetCard.mp m
  exact mem_biUnion.mpr ⟨i,h,mem_powersetCard.mpr ⟨sub.trans (monoV z),pc⟩⟩

lemma valid (b : Batch k d β I E L) (hk : 2 ≤ k) (hb : 2 ≤ β ∨ (1 ≤ β ∧ d ∣ 2)) (ne : I.Nonempty) :
    Valid k d (2*β+1) (I.biUnion E) (I.biUnion (shadowAll E)) := by
  constructor
  · intro e h
    obtain ⟨i,m,x⟩ := mem_biUnion.mp h
    exact (b.seed i m).triple _ x
  · obtain ⟨i,h⟩ := ne
    obtain ⟨e,m⟩ := (b.seed i h).ne
    exact ⟨e,mem_biUnion.mpr ⟨i,h,m⟩⟩
  · intro p m
    obtain ⟨i,h,y⟩ := mem_biUnion.mp m
    obtain ⟨s,c⟩ := mem_powersetCard.mp y
    have t : E i ⊆ I.biUnion E := fun _ z => mem_biUnion.mpr ⟨i,h,z⟩
    exact ⟨c,s.trans (monoV t)⟩
  · exact fun _ s n l => (analyze b hk hb s n l).1
  · exact fun _ s t l => ((analyze b hk hb s t.1 l).2 t).1
  exact fun _ s t l => ((analyze b hk hb s t.1 l).2 t).2

end

theorem liftWith (hk : 2 ≤ k) (hb : 1 ≤ β) (choice : 2 ≤ β ∨ (1 ≤ β ∧ d ∣ 2))
    (v : Valid k d β F P) {ε : ℝ} (ep : 0 < ε) :
    ∃ G Q : System, Valid k d (2*β+1) G Q ∧ ratio F P - ε ≤ ratio G Q ∧
      (k ≤ 2*β+1 → Adm k F → Adm k G) := by
  by_cases paid : (V F).powersetCard 2 ⊆ P
  · refine ⟨F,P,⟨v.triple,v.ne,v.pair,v.sparse,v.divides,?_⟩,by linarith,fun _ => id⟩
    intro S s _ _ _ p m
    obtain ⟨u,h⟩ := mem_powersetCard.mp m
    exact paid (mem_powersetCard.mpr ⟨u.trans (monoV s),h⟩)
  have e : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr v.ne
  let δ := ε/F.card
  have dp : 0 < δ := div_pos ep e
  obtain ⟨M,C,R,h,t,u,c,A⟩ := sharpCopies v dp
  obtain ⟨N,s,l,g⟩ := deletion h
  have x : (M.card:ℝ) ≤ (N.card:ℝ) + (failures k C R M).card := by exact_mod_cast l
  have y := mul_le_mul_of_nonneg_left x dp.le
  have z : ((N.biUnion (unpaid C R)).card:ℝ) ≤ ((M.biUnion (unpaid C R)).card:ℝ) := by
    exact_mod_cast card_le_card (biUnion_subset_biUnion_of_subset_left (unpaid C R) s)
  have ne : N.Nonempty := by
    by_contra! bad
    rw [bad,card_empty,Nat.cast_zero] at y
    linarith [Nat.cast_nonneg (α:=ℝ) (M.biUnion (unpaid C R)).card]
  have w := valid g hk choice ne
  obtain ⟨eq,b⟩ := g.cost hk (e:=F.card) (j:=P.card) (fun i m => t i (s m)) (fun i m => u i (s m))
  have area : ((N.biUnion (shadowAll C)).card:ℝ) ≤
      (N.card:ℝ)*P.card + ((N.biUnion (unpaid C R)).card:ℝ) := by exact_mod_cast b
  have loss : ((N.biUnion (unpaid C R)).card:ℝ) ≤ δ*N.card := by linarith
  refine ⟨_,_,w,compareRate (m:=(N.card:ℝ)) ep e ?_ ?_ ?_ ?_ (area.trans (add_le_add_right loss _)),?_⟩
  · exact_mod_cast (show 1 ≤ P.card from paidPosOne v hk hb)
  · exact_mod_cast card_pos.mpr ne
  · exact_mod_cast paidPos w hk (by omega)
  · exact_mod_cast eq
  intro hit a
  refine ⟨w.triple,fun S q n l => ?_⟩
  have low := w.sparse S q n l
  refine ⟨low,fun eqn => ?_⟩
  by_contra! high
  -- In general β can be small, so for this conclusion we require
  -- that the payment threshold reaches k.
  obtain ⟨i,m,t'⟩ := (inside g hk choice q ⟨n,by omega⟩ l).2 (by omega)
  exact high.not_ge (((A a i (s m)).2 S t' n l).2 eqn)

theorem lift32 (hk : 2 ≤ k) (d : ℕ) : Lift k d := by
  intro b hb F P v ε ep
  obtain ⟨G,Q,w,c,_⟩ := liftWith hk (by omega) (.inl hb) v ep
  exact ⟨G,Q,w,c⟩

theorem dense (hk : 2 ≤ k) (a : Adm k F) (z : F.Nonempty) :
    Dense k ((F.card:ℝ)/(2*((pairs F (k/2)).card:ℝ))) := by
  have v := halfValid a z
  intro b hb
  have l : b < ratio F (pairs F (k/2))/2 := by
    unfold ratio
    rwa [← div_mul_eq_div_div,mul_comm]
  obtain ⟨G,Q,w,c,u⟩ := liftWith hk (by omega) (.inr ⟨by omega,one_dvd _⟩) v (sub_pos.mpr l)
  have h : Valid k 1 k G Q :=
    ⟨w.triple,w.ne,w.pair,w.sparse,w.divides,fun _ s t e _ => w.paid _ s t e (by omega)⟩
  exact packCovered hk (u (by omega) a) h b (by linarith)

theorem packing (hk : 2 ≤ k) : PackAll k := by
  intro F a z b hb
  exact (dense hk a z b hb).mono fun n h => h.trans_le (admLe (by omega) n)


variable {α : Type} [DecidableEq α] {X : Finset α} {E J : Fam α}

/-- Lemma 3.2 for arbitrary finite ambient sets, including isolated points.
    Neither divisibility of k nor the choice of d is needed to lift. -/
theorem arbitrarySeed (hk : 2 ≤ k) (hb : 2 ≤ β) (a : PaperSeed k d β X E J)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ (Y : Finset ℕ) (F P : System), PaperSeed k d (2*β+1) Y F P ∧
      (E.card:ℝ)/J.card - ε ≤ (F.card:ℝ)/P.card := by
  obtain ⟨A,B,v,e,l⟩ := a.reduce
  have p : 0 < (B.card:ℝ) := by exact_mod_cast paidPos v hk hb
  obtain ⟨F,P,u,w⟩ := lift32 hk d β hb A B v ε ep
  refine ⟨V F,F,P,paperOfValid u hk (by omega),le_trans ?_ w⟩
  rw [ratio,e]
  exact sub_le_sub (div_le_div_of_nonneg_left
    (Nat.cast_nonneg E.card) p (by exact_mod_cast l)) le_rfl


end
end BES.Revision.Sampling
end
