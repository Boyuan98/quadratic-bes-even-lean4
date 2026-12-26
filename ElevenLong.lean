module
public import TenStart
@[expose] public section
namespace BES.Ten
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}

-- Select five-edge witnesses with all later seven-edge extensions kept separate.
lemma fan (a : Adm (12*m) G) (hm : 2 ≤ m) (x : Box G A b) (l : b ≤ 6)
    (s : L ⊆ G) (d : Disjoint A L) (P : Fam α)
    (w : ∀ p ∈ P, p ∈ allP A ∧ Long L p) (S : Fam α) (u : Span G S i)
    (v : A ⊆ S) (e : ∀ p ∈ P, ∀ T j, Box L T j → j ≤ 7 → p ∈ allP T → Disjoint S T) :
    ∃ X, S ⊆ X ∧ Span G X (i+5*P.card) ∧
      ∀ q ∈ allP A, q ∉ P → ∀ T j, Box L T j → j ≤ 7 → q ∈ allP T →
        Disjoint S T → Disjoint X T := by
  induction P using Finset.induction_on with
  | empty => exact ⟨S,Subset.rfl,by simpa,fun _ _ _ _ _ _ _ _ z => z⟩
  | @insert p P n ih =>
    obtain ⟨h,W,g,k,_⟩ := w p (mem_insert_self _ _)
    obtain ⟨X,r,t,y⟩ := ih (fun q z => w q (mem_insert_of_mem z))
      (fun q z => e q (mem_insert_of_mem z))
    have sep := y p h n W 5 g (by decide) (lock k)
      (e p (mem_insert_self _ _) W 5 g (by decide) (lock k))
    refine ⟨X ∪ W,r.trans subset_union_left,?_,?_⟩
    · rw [card_insert_of_notMem n,mul_add,mul_one,← add_assoc]
      exact t.join (spanBox (liftBox g s)) sep (allMono (v.trans r) h) (lock k)
    intro q z o T j bT lt mT dis
    have neq : p ≠ q := by rintro rfl;exact o (mem_insert_self _ _)
    refine disjoint_union_left.mpr ⟨y q z (fun m => o (mem_insert_of_mem m)) T j bT lt mT dis,?_⟩
    exact separate a x.sub (g.sub.trans s) (bT.sub.trans s) x.t g.t bT.t
      (Disjoint.mono_right g.sub d) (Disjoint.mono_right bT.sub d)
      (by rw [x.c,g.c,bT.c];omega) (mem_powersetCard.mp h).2 (mem_powersetCard.mp z).2 neq
      (mem_powersetCard.mp (lock k)).1 (mem_powersetCard.mp h).1
      (mem_powersetCard.mp mT).1 (mem_powersetCard.mp z).1

lemma longLimit (a : Residual 12 m G) (hm : 2 ≤ m) (x : Box G A b) (l : b ≤ 6)
    (s : L ⊆ G) (u : Span G S i) (v : A ⊆ S) (d : Disjoint S L)
    (eq : i+5*n = 24) : cnt (allP A) (Long L) ≤ n+1 := by
  by_contra! bad
  let P := (allP A).filter (Long L)
  obtain ⟨H,r,c⟩ := exists_subset_card_eq (show n ≤ P.card by change n ≤ cnt (allP A) (Long L);omega)
  have p2 : 2 ≤ (P \ H).card := by
    rw [card_sdiff_of_subset r,c]
    change 2 ≤ cnt (allP A) (Long L) - n
    omega
  obtain ⟨p,ph⟩ := card_pos.mp (show 0 < (P \ H).card by omega)
  obtain ⟨q,qh,ne⟩ := alt p2 p
  obtain ⟨z,hp⟩ := mem_sdiff.mp ph
  obtain ⟨w,hq⟩ := mem_sdiff.mp qh
  obtain ⟨pp,W,g,k,_⟩ := mem_filter.mp z
  obtain ⟨qq,U,_,kq,T,t,j,_⟩ := mem_filter.mp w
  have kt := allMono j (lock kq)
  have da := Disjoint.mono_left v d
  obtain ⟨X,f,y,sep⟩ := fan a.adm hm x l s da H (fun p m => mem_filter.mp (r m)) S u v
    (fun _ _ _ _ b _ _ => Disjoint.mono_right b.sub d)
  rw [c,eq] at y
  have dw := sep p pp hp W 5 g (by decide) (lock k) (Disjoint.mono_right g.sub d)
  have dt := sep q qq hq T 7 t le_rfl kt (Disjoint.mono_right t.sub d)
  have wt := separate a.adm x.sub (g.sub.trans s) (t.sub.trans s) x.t g.t t.t
    (Disjoint.mono_right g.sub da) (Disjoint.mono_right t.sub da)
    (by rw [x.c,g.c,t.c];omega) (mem_powersetCard.mp pp).2 (mem_powersetCard.mp qq).2 ne
    (mem_powersetCard.mp (lock k)).1 (mem_powersetCard.mp pp).1
    (mem_powersetCard.mp kt).1 (mem_powersetCard.mp qq).1
  have b1 := y.join (spanBox (liftBox g s)) dw (allMono (v.trans f) pp) (lock k)
  have b2 := b1.join (spanBox (liftBox t s)) (disjoint_union_left.mpr ⟨dt,wt⟩)
    (allMono ((v.trans f).trans subset_union_left) qq) kt
  exact no2436 a hm y b2 (subset_union_left.trans subset_union_left)

theorem aLongLimit (a : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E) (x : A ∈ C) :
    cnt (allP A) (Long L) ≤ 5 :=
  longLimit (n:=4) a hm (f.aa x) (by decide) f.ll (spanBox (f.aa x)) Subset.rfl
    (f.al x Subset.rfl) rfl

theorem bLongLimit (a : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E) (x : B ∈ E)
    (l : 3 ≤ (meet B C).card) : cnt (allP B) (Long L) ≤ 3 := by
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
  exact longLimit (n:=2) a hm b (by decide) f.ll j (subset_union_left.trans subset_union_left)
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨f.bl x Subset.rfl,f.al y Subset.rfl⟩,
      f.al z Subset.rfl⟩) rfl

end
end BES.Ten
end
