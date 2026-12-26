module
public import Paper
@[expose] public section
/-!
The 24- and 36-edge obstructions in the revised Lemma 8.3. Adapted
from ElevenLong and ElevenStar with weaker hypotheses. No locking,
safety predicate, canonical witness, prescribed weight, or ownership
of a contact is needed. Only the two actual witness sizes are used.
-/
namespace BES.Revision.Blocks
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine Ten
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y H M P L : Fam α}
  {p q r : Finset α} {i j n m b : ℕ} {C E : Finset (Fam α)}

structure Condition (m : ℕ) (G : Fam α) : Prop where
  adm : Adm (12*m) G
  forbid : ∀ X Y, Box G X 24 → Box G Y 36 → X ⊆ Y → False

theorem conditionOfOrdinary (h : Ordinary m G) (hm : 2 ≤ m) : Condition m G :=
  ⟨h.adm, fun _ _ t u s => noPairRun h hm (spanBox t) (spanBox u) s⟩

theorem exclude (a : Condition m G) (hm : 2 ≤ m)
    (x : Span G X 24) (y : Span G Y 36) (s : X ⊆ Y) : False := by
  obtain ⟨t,l⟩ := x.force a.adm (by omega)
  exact a.forbid X Y t (y.force a.adm (by omega)).1 s

def both (L : Fam α) (p : Finset α) := Witness L p 5 ∧ Witness L p 7

/-- Starting from S, add a five-edge witness at each pair of P.
    Preserve the option of using a witness of size at most seven at
    a different pair. Only the witnesses indexed by P need be disjoint
    from S at the start. -/
lemma fiveAtEach (a : Adm (12*m) G) (hm : 2 ≤ m) (x : Box G A b) (l : b ≤ 6)
    (s : L ⊆ G) (d : Disjoint A L) (P : Fam α)
    (w : ∀ p ∈ P, p ∈ allP A ∧ both L p) (S : Fam α) (u : Span G S i)
    (v : A ⊆ S) (e : ∀ p ∈ P, ∀ T j, Box L T j → j ≤ 7 → p ∈ allP T → Disjoint S T) :
    ∃ X, S ⊆ X ∧ Span G X (i+5*P.card) ∧
      ∀ q ∈ allP A, q ∉ P → ∀ T j, Box L T j → j ≤ 7 → q ∈ allP T →
        Disjoint S T → Disjoint X T := by
  induction P using Finset.induction_on with
  | empty => exact ⟨S,Subset.rfl,by simpa,fun _ _ _ _ _ _ _ _ z => z⟩
  | @insert p P n ih =>
    obtain ⟨h,y₀⟩ := w p (mem_insert_self _ _)
    obtain ⟨W,g,k⟩ := getBox y₀.1
    obtain ⟨X,r,t,y⟩ := ih (fun q z => w q (mem_insert_of_mem z))
      (fun q z => e q (mem_insert_of_mem z))
    have sep := y p h n W 5 g (by decide) k
      (e p (mem_insert_self _ _) W 5 g (by decide) k)
    refine ⟨X ∪ W,r.trans subset_union_left,?_,?_⟩
    · rw [card_insert_of_notMem n,mul_add,mul_one,← add_assoc]
      exact t.join (spanBox (liftBox g s)) sep (allMono (v.trans r) h) k
    intro q z o T j bT lt mT dis
    have neq : p ≠ q := by rintro rfl;exact o (mem_insert_self _ _)
    refine disjoint_union_left.mpr ⟨y q z (fun m => o (mem_insert_of_mem m)) T j bT lt mT dis,?_⟩
    exact separate a x.sub (g.sub.trans s) (bT.sub.trans s) x.t g.t bT.t
      (Disjoint.mono_right g.sub d) (Disjoint.mono_right bT.sub d)
      (by rw [x.c,g.c,bT.c];omega) (mem_powersetCard.mp h).2 (mem_powersetCard.mp z).2 neq
      (mem_powersetCard.mp k).1 (mem_powersetCard.mp h).1
      (mem_powersetCard.mp mT).1 (mem_powersetCard.mp z).1

lemma limit57 (a : Condition m G) (hm : 2 ≤ m) (x : Box G A b) (l : b ≤ 6)
    (s : L ⊆ G) (u : Span G S i) (v : A ⊆ S) (d : Disjoint S L)
    (eq : i+5*n = 24) : cnt (allP A) (both L) ≤ n+1 := by
  by_contra! bad
  let P := (allP A).filter (both L)
  obtain ⟨H,r,c⟩ := exists_subset_card_eq (show n ≤ P.card by change n ≤ cnt (allP A) (both L);omega)
  have p2 : 2 ≤ (P \ H).card := by
    rw [card_sdiff_of_subset r,c]
    change 2 ≤ cnt (allP A) (both L) - n
    omega
  obtain ⟨p,ph⟩ := card_pos.mp (show 0 < (P \ H).card by omega)
  obtain ⟨q,qh,ne⟩ := alt p2 p
  obtain ⟨z,hp⟩ := mem_sdiff.mp ph
  obtain ⟨w,hq⟩ := mem_sdiff.mp qh
  obtain ⟨pp,h₅⟩ := mem_filter.mp z
  obtain ⟨W,g,k⟩ := getBox h₅.1
  obtain ⟨qq,h₇⟩ := mem_filter.mp w
  obtain ⟨T,t,kt⟩ := getBox h₇.2
  have da := Disjoint.mono_left v d
  obtain ⟨X,f,y,sep⟩ := fiveAtEach a.adm hm x l s da H (fun p m => mem_filter.mp (r m)) S u v
    (fun _ _ _ _ b _ _ => Disjoint.mono_right b.sub d)
  rw [c,eq] at y
  have dw := sep p pp hp W 5 g (by decide) k (Disjoint.mono_right g.sub d)
  have dt := sep q qq hq T 7 t le_rfl kt (Disjoint.mono_right t.sub d)
  have wt := separate a.adm x.sub (g.sub.trans s) (t.sub.trans s) x.t g.t t.t
    (Disjoint.mono_right g.sub da) (Disjoint.mono_right t.sub da)
    (by rw [x.c,g.c,t.c];omega) (mem_powersetCard.mp pp).2 (mem_powersetCard.mp qq).2 ne
    (mem_powersetCard.mp k).1 (mem_powersetCard.mp pp).1
    (mem_powersetCard.mp kt).1 (mem_powersetCard.mp qq).1
  have b1 := y.join (spanBox (liftBox g s)) dw (allMono (v.trans f) pp) k
  have b2 := b1.join (spanBox (liftBox t s)) (disjoint_union_left.mpr ⟨dt,wt⟩)
    (allMono ((v.trans f).trans subset_union_left) qq) kt
  exact exclude a hm y b2 (subset_union_left.trans subset_union_left)

theorem fourBlock (a : Condition m G) (hm : 2 ≤ m) (f : Frame G M L C E) (x : A ∈ C) :
    cnt (allP A) (both L) ≤ 5 :=
  limit57 (n:=4) a hm (f.aa x) (by decide) f.ll (spanBox (f.aa x)) Subset.rfl
    (f.al x Subset.rfl) rfl

theorem sixBlock (a : Condition m G) (hm : 2 ≤ m) (f : Frame G M L C E) (x : B ∈ E)
    (l : 2 ≤ (meet B C).card) : cnt (allP B) (both L) ≤ 3 := by
  obtain ⟨p,h⟩ := card_pos.mp (show 0 < (meet B C).card by omega)
  obtain ⟨q,k,n⟩ := alt (show 2 ≤ (meet B C).card by omega) p
  obtain ⟨v,A,y,w⟩ := mem_filter.mp h
  obtain ⟨t,D,z,u⟩ := mem_filter.mp k
  have b := f.six.block _ x
  have ne : A ≠ D := by
    rintro rfl
    exact n (Box.only f.a b (f.aa y) (f.ab y x).symm (by decide) v w t u)
  have g := (spanBox b).join (spanBox (f.aa y)) (f.ab y x).symm v w
  have j := g.join (spanBox (f.aa z)) (disjoint_union_left.mpr ⟨(f.ab z x).symm,f.four.pw y z ne⟩)
    (allMono subset_union_left t) u
  exact limit57 (n:=2) a hm b (by decide) f.ll j (subset_union_left.trans subset_union_left)
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨f.bl x Subset.rfl,f.al y Subset.rfl⟩,
      f.al z Subset.rfl⟩) rfl

/-- Three contacts at A suffice if one six-edge neighbour has three contacts.
    In the application there are four split payments. -/
theorem threeContacts (a : Condition m G) (hm : 2 ≤ m) (f : Frame G M L C E) (x : A ∈ C)
    (l : 3 ≤ cnt (allP A) (inside E)) (u : p ∈ allP A) (v : rich C E p)
    (w : q ∈ allP A) (z : Witness L q 5)
    (k : r ∈ allP A) (j : Witness L r 1) (ne : q ≠ r) : False := by
  obtain ⟨B,h,b,c⟩ := v
  obtain ⟨X,t,inc,dis,more⟩ := star f x u h b c
  obtain ⟨W,g,qw⟩ := getBox z
  obtain ⟨T,y,rt⟩ := getBox j
  have dt := apartOn f.a (f.aa x) (liftBox g f.ll) (liftBox y f.ll) (f.al x g.sub)
    (f.al x y.sub) (by decide) ne w qw k rt
  have y1 := t.join (spanBox (liftBox g f.ll)) (Disjoint.mono_right g.sub dis) (allMono inc w) qw
  have y2 := y1.join (spanBox (liftBox y f.ll)) (disjoint_union_left.mpr
    ⟨Disjoint.mono_right y.sub dis,dt⟩) (allMono (inc.trans subset_union_left) k) rt
  have dp : ∀ D ∈ E, B ≠ D → Disjoint (X ∪ W ∪ T) D :=
    fun _ m n => disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨more _ m n,(f.bl m g.sub).symm⟩,(f.bl m y.sub).symm⟩
  obtain ⟨p₁,m₁,n₁⟩ := alt (show 2 ≤ ((allP A).filter (inside E)).card from le_trans (by decide) l) p
  obtain ⟨p₂,m₂,n₂,n₃⟩ := extra l p p₁
  obtain ⟨u₁,D,d,v₁⟩ := mem_filter.mp m₁
  obtain ⟨u₂,H,o,v₂⟩ := mem_filter.mp m₂
  have i : A ⊆ X ∪ W ∪ T := (inc.trans subset_union_left).trans subset_union_left
  have y3 := y2.join (spanBox (f.six.block _ d)) (dp D d (otherB f x h b u d v₁ u₁ n₁))
    (allMono i u₁) v₁
  have y4 := y3.join (spanBox (f.six.block _ o)) (disjoint_union_left.mpr
    ⟨dp H o (otherB f x h b u o v₂ u₂ n₂),f.six.pw d o (otherB f x d v₁ u₁ o v₂ u₂ n₃)⟩)
    (allMono (i.trans subset_union_left) u₂) v₂
  exact exclude a hm y2 y4 (subset_union_left.trans subset_union_left)

end
end BES.Revision.Blocks
end
