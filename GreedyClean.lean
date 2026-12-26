module
public import GreedySpill
@[expose] public section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}

/-- With no extra witness, the indicated conflict is the only one to charge. -/
structure Board.Unique (H : Board ι r k j) (X Y : Finset ι) (f : ι) (z : Tag ι) (B : Finset ι) :
    Prop where
  separate : Disjoint Y B
  source : ∀ M, H.offers X f M z ↔ B ⊆ M
  alone : ∀ u, H.offers X f (Y ∪ B) u → u = z

lemma paidUnique (h : p ∈ H.paid X) (m : p ∈ H.pay f)
    (e : H.pt f ∩ H.v (X ∪ Y) = p) :
    H.Unique X Y f (.pair p) ∅ := by
  refine ⟨by simp,fun M => ⟨fun _ => empty_subset _,fun _ => ⟨h,m⟩⟩,?_⟩
  rw [union_empty]
  intro u a
  have pc := (pairInfo h).2
  cases u with
  | pair q =>
    obtain ⟨b,c⟩ := a
    obtain ⟨w,g⟩ := pairInfo b
    have sub := subset_inter (mem_powersetCard.mp (H.inside _ c)).1 (w.trans (vMono (subset_union_left (s₂:=Y))))
    rw [e] at sub
    exact congrArg Tag.pair (eq_of_subset_of_card_le sub (by omega))
  | link i C =>
    obtain ⟨b,c,v,t,w⟩ := a
    have sub : C.erase f ⊆ X ∪ Y := by
      intro z y
      obtain ⟨n,g⟩ := mem_erase.mp y
      by_cases d : z = i
      · exact mem_union_left _ (d.symm ▸ b)
      exact mem_union_right _ (w (mem_rest.mpr ⟨n,d,g⟩))
    have le := (c.touch (mem_of_mem_erase t)).trans
      (card_le_card (inter_subset_inter Subset.rfl (vMono sub)))
    rw [e,pc] at le
    omega

lemma linkUnique (t : H.Test X Y) (c : H.Crit C) (m : x ∈ X) (v : x ∈ C)
    (u : f ∈ C.erase x) (h : H.Fresh (X ∪ Y) C x) :
    H.Unique X Y f (.link x C) (rest C x f) := by
  have d := h.sep c v
  refine ⟨(h.stats c v u).2.2.2,fun M => ⟨fun a => a.2.2.2.2,fun a => ⟨m,c,v,u,a⟩⟩,?_⟩
  intro z a
  cases z with
  | pair p =>
    obtain ⟨b,y⟩ := a
    exact (disjoint_left.mp (h.charge c v u) y (paidMono subset_union_left b)).elim
  | link i D =>
    obtain ⟨b,l,g,q,w⟩ := a
    have sub : D ⊆ (X ∪ Y) ∪ C := by
      have eq : insert i (insert f (rest D i f)) = D := by rw [rest,insert_erase q,insert_erase g]
      rw [← eq]
      exact insert_subset (mem_union_left _ (mem_union_left _ b))
        (insert_subset (mem_union_right _ (mem_of_mem_erase u))
          (w.trans (union_subset_union subset_union_right restSub)))
    have y := h.noOther c (mem_union_left _ m) v t.lin l sub u (mem_of_mem_erase q)
    subst D
    have sx : i = x := by
      by_contra e
      exact disjoint_left.mp d (mem_erase.mpr ⟨e,g⟩) (mem_union_left _ b)
    subst i
    rfl

lemma Board.Unique.only {z : Tag ι} (a : H.Unique X Y f z B)
    (m : H.Ready (insert f X) (Y ∪ B) M) (n : ¬ H.extra X (Y ∪ B) f M) :
    H.ticket X Y f z M := by
  have o := (a.source M).mpr (subset_union_right.trans m.1)
  refine ⟨⟨⟨subset_union_left.trans m.1,m.2⟩,Board.killOf o⟩,Board.chosen o ?_⟩
  intro y u
  apply a.alone
  cases y with
  | pair p => exact u
  | link i C =>
    obtain ⟨w,c,g,v,r⟩ := u
    refine ⟨w,c,g,v,?_⟩
    by_contra t
    exact n ⟨m.1,i,w,C,betweenMem.mpr ⟨c,g,v,t⟩,r⟩

lemma Board.Unique.bounds {z : Tag ι} (a : H.Unique X Y f z B)
    (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (lx : X.card ≤ l) (ly : (Y ∪ B).card ≤ l) :
    fee H n μ X Y f z * (base n r)^B.card ≤ mom H n μ (insert f X) (Y ∪ B) ∧
    mom H n μ (insert f X) (Y ∪ B) ≤ fee H n μ X Y f z * (base n r)^B.card + spill r k l T/n := by
  have d := basePos w.pos r
  have e : fee H n μ X Y f z * (base n r)^B.card =
      (base n r)^(Y ∪ B).card * μ.prob (H.ticket X Y f z) := by
    rw [fee,card_union_of_disjoint a.separate,pow_add,mul_right_comm]
  rw [e,mom]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply μ.le
    intro M v
    exact ⟨union_subset v.1.1.1 ((a.source M).mp (offered v)),v.1.1.2⟩
  have u := μ.gap (a₁:=H.Ready (insert f X) (Y ∪ B)) (a₂:=H.ticket X Y f z)
    (H.extra X (Y ∪ B) f) (fun _ m => or_iff_not_imp_right.mpr (a.only m))
  apply (mul_le_mul_of_nonneg_left u (pow_nonneg d.le (Y ∪ B).card)).trans
  rw [mul_add]
  exact add_le_add le_rfl (w.extra cap tp lx ly f)

end
end BES.Greedy
end
