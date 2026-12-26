module
public import GreedyClean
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

def leftCount (C Y : Finset ι) (x : ι) := (C.erase x \ Y).card

lemma Board.Test.left (t : H.Test X Y) (m : x ∈ X) (c : H.Crit C) (v : x ∈ C) :
    1 ≤ leftCount C Y x ∧ leftCount C Y x ≤ C.card-1 := by
  have y : ¬ C.erase x ⊆ Y := (t.free _ m).2 C c v
  have a := card_le_card (show C.erase x \ Y ⊆ C.erase x from sdiff_subset)
  rw [card_erase_of_mem v] at a
  exact ⟨card_pos.mpr (sdiff_nonempty.mpr y),a⟩

lemma dirtyOutside (t : H.Test X Y) (m : x ∈ X) (c : H.Crit C) (v : x ∈ C)
    (z : ¬ H.Fresh (X ∪ Y) C x) :
    (H.v C \ H.v (X ∪ Y)).card < r*leftCount C Y x := by
  by_cases a : Disjoint (C.erase x) Y
  · have s : H.pt x ⊆ H.v (X ∪ Y) := vMem (mem_union_left _ m)
    have sub : H.v C \ H.v (X ∪ Y) ⊆ H.v C \ H.pt x := sdiff_subset_sdiff Subset.rfl s
    have l : H.v C \ H.v (X ∪ Y) ⊂ H.v C \ H.pt x := by
      refine ⟨sub,fun w => z (disjoint_left.mpr ?_)⟩
      exact fun i p q => (mem_sdiff.mp (w p)).2 q
    rw [leftCount,sdiff_eq_self_of_disjoint a,← c.cut v]
    exact card_lt_card l
  obtain ⟨y,u,b⟩ := not_disjoint_iff.mp a
  have l : 2 ≤ (C ∩ insert x Y).card := by
    have s : ({y,x} : Finset ι) ⊆ C ∩ insert x Y := by
      refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
      · exact mem_inter.mpr ⟨mem_of_mem_erase u,mem_insert_of_mem b⟩
      exact mem_inter.mpr ⟨v,mem_insert_self _ _⟩
    exact (card_pair (mem_erase.mp u).1).ge.trans (card_le_card s)
  have ss : C ∩ insert x Y ⊂ C := by
    refine ⟨inter_subset_left,fun q => (t.free x m).2 C c v ?_⟩
    intro i a
    exact (mem_insert.mp (mem_inter.mp (q (mem_of_mem_erase a))).2).resolve_left (mem_erase.mp a).1
  have g := c.grow ss l
  have e : C \ (C ∩ insert x Y) = C.erase x \ Y := by
    ext i
    simp only [mem_sdiff,mem_inter,mem_insert,mem_erase];tauto
  rw [e] at g
  have w : C ∩ insert x Y ⊆ X ∪ Y :=
    inter_subset_right.trans (insert_subset (mem_union_left _ m) subset_union_right)
  exact lt_of_le_of_lt (card_le_card (sdiff_subset_sdiff Subset.rfl (vMono w))) g

lemma feeLe (n : ℕ) (μ : Law (Finset ι)) (H : Board ι r k j) (X Y : Finset ι) (f : ι) (z : Tag ι) :
    fee H n μ X Y f z ≤ mom H n μ (insert f X) Y :=
  mul_le_mul_of_nonneg_left (μ.le fun _ m => m.1.1) (by unfold base;positivity)

lemma feeBound (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (ly : Y.card ≤ l) (c : H.Crit C) (_v : x ∈ C) (u : f ∈ C.erase x) :
    fee H n μ X Y f (.link x C) * (base n r)^(leftCount C Y x) ≤
    T^(l+k) * base n r := by
  have tp' : 0 < T := by linarith
  have d := basePos w.pos r
  by_cases b : f ∈ Y
  · have z : μ.prob (H.ticket X Y f (.link x C)) = 0 :=
      μ.zero fun _ a => (a.1.1.2 _ (mem_insert_self _ _)).out (a.1.1.1 b)
    rw [fee,z,mul_zero,zero_mul]
    positivity
  have y := cap.events (P:=H.ticket X Y f (.link x C)) (B:=rest C x f) (Y:=Y)
    (a:=l+k) w.pos tp (fun _ m => ⟨m.1.1.1,(offered m).2.2.2.2⟩)
    (Nat.add_le_add ly ((card_le_card (sdiff_subset.trans restSub)).trans c.high))
  have z : leftCount C Y x = (rest C x f \ Y).card + 1 := by
    have e : rest C x f \ Y = (C.erase x \ Y).erase f := by ext; simp;tauto
    rw [e]
    exact (card_erase_add_one (mem_sdiff.mpr ⟨u,b⟩)).symm
  rw [z,pow_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right y d.le

end
end BES.Greedy
end
