module
public import RevisionReturnEnds
@[expose] public section
/-! Common geometric inequalities for both four-block budgets.
j selects the live three-edge charges, r distinguishes a simple
split from a mark, and x selects partial contact payments. -/
namespace BES.Revision.Return
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine Ten
open BES.Revision.Blocks
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y H M P L : Fam α}
  {p q r : Finset α} {i j n m b : ℕ} {C E : Finset (Fam α)}
  {l v : Finset α → Prop} {w : Finset α → ℕ}

variable {j₀ r₀ x₀ : Finset α → Prop}

def live (L : Fam α) (E : Finset (Fam α)) (j₀ : Finset α → Prop) (p : Finset α) :=
  active L E p ∧ j₀ p
def short (L : Fam α) (E : Finset (Fam α)) (j₀ : Finset α → Prop) (p : Finset α) :=
  live L E j₀ p ∧ ¬ Ext L (mark L p) 5
def one (L : Fam α) (E : Finset (Fam α)) (j₀ r₀ : Finset α → Prop) (p : Finset α) :=
  short L E j₀ p ∧ r₀ p
def tiny (L : Fam α) (E : Finset (Fam α)) (j₀ r₀ : Finset α → Prop) (p : Finset α) :=
  short L E j₀ p ∧ ¬ r₀ p
def extended (L : Fam α) (E : Finset (Fam α)) (j₀ : Finset α → Prop) (p : Finset α) :=
  live L E j₀ p ∧ Ext L (mark L p) 5
def kept (L : Fam α) (C E : Finset (Fam α)) (j₀ r₀ : Finset α → Prop) (p : Finset α) :=
  one L E j₀ r₀ p ∧ used L C E p
def sent (L : Fam α) (C E : Finset (Fam α)) (j₀ r₀ : Finset α → Prop) (p : Finset α) :=
  one L E j₀ r₀ p ∧ oddEnd L C E p

lemma addKinds (A L : Fam α) (E : Finset (Fam α)) (j₀ r₀ : Finset α → Prop) :
    cnt (allP A) (one L E j₀ r₀) + cnt (allP A) (tiny L E j₀ r₀) +
    cnt (allP A) (extended L E j₀) = cnt (allP A) (live L E j₀) := by
  rw [cntAdd (w:=short L E j₀) (by intro p;unfold one tiny;tauto) (fun _ h g => g.2 h.2)]
  exact cntAdd (by intro p;unfold short extended;tauto) (fun _ h g => h.2 g.2)

lemma areaBound (f : Frame G M L C E) (x : A ∈ C) :
    cnt (allP A) (active L E) + cnt (allP A) (hitB C E) + cnt (allP A) (single L E) ≤ 15 := by
  rw [cntAdd (w:=fun p => active L E p ∨ hitB C E p) (fun _ => Iff.rfl) (fun _ m n => m.1 n.1)]
  rw [cntAdd (w:=fun p => (active L E p ∨ hitB C E p) ∨ single L E p) (fun _ => Iff.rfl)
    (by
      rintro _ (h|h) g
      · exact freeShadow f.clean h.2.1 h.2.2 (.inl rfl) g.2
      exact g.1 h.1)]
  exact le_trans (cntBound (Z:=allP A) (fun _ u _ => u)) (le_of_eq (f.aa x).count)

lemma allContacts (A : Fam α) (C E : Finset (Fam α)) :
    cnt (allP A) (part C E) + cnt (allP A) (full C E) = cnt (allP A) (hitB C E) :=
  cntAdd (by intro p;unfold part full;tauto) (fun _ h g => h.2 g.2)

set_option maxHeartbeats 1300000

theorem restrictions (f : Frame G M L C E) (x : A ∈ C) (j₀ r₀ : Finset α → Prop)
    (partly : ∀ p, x₀ p → part C E p)
    (longs : ∀ p, l p → Long L p)
    (more : ∀ p ∈ allP A, v p → Quiet A L E ∧ ∀ q ∈ allP A, ¬ live L E j₀ q) :
    Cost.Four (cnt (allP A) (mate C A)) (cnt (allP A) (single L E))
      (cnt (allP A) x₀) (cnt (allP A) (full C E))
      (cnt (allP A) (kept L C E j₀ r₀)) (cnt (allP A) (sent L C E j₀ r₀))
      (cnt (allP A) (one L E j₀ r₀)) (cnt (allP A) (tiny L E j₀ r₀))
      (cnt (allP A) (extended L E j₀)) (cnt (allP A) l) (cnt (allP A) v) := by
  have xy := allContacts A C E
  have small : cnt (allP A) x₀ ≤ cnt (allP A) (part C E) := cntMono fun p _ => partly p
  have z : cnt (allP A) (kept L C E j₀ r₀) ≤ cnt (allP A) (used L C E) :=
    cntMono fun _ _ h => h.2
  have slots4 := slotsSum f x
  have here : cnt (allP A) (kept L C E j₀ r₀) ≤ cnt (allP A) (one L E j₀ r₀) :=
    cntMono fun _ _ h => h.1
  have there : cnt (allP A) (sent L C E j₀ r₀) ≤ cnt (allP A) (one L E j₀ r₀) :=
    cntMono fun _ _ h => h.1
  have incoming : cnt (allP A) (sent L C E j₀ r₀) ≤ cnt (allP A) (oddEnd L C E) :=
    cntMono fun _ _ h => h.2
  have kinds := addKinds A L E j₀ r₀
  have act : cnt (allP A) (live L E j₀) ≤ cnt (allP A) (active L E) :=
    cntMono fun _ _ h => h.1
  have size := areaBound f x
  refine ⟨oneMate f x,oneSingle f x,by omega,here,there,by omega,?_,?_,?_,?_,?_,?_⟩
  · exact fun h g => smallSY f x (by omega) (by omega)
  · exact fun h => manyContact f x (by omega)
  · intro h
    obtain ⟨p,i,b⟩ := cntPos (show 0 < cnt (allP A) (live L E j₀) by omega)
    have lz : cnt (allP A) l = 0 := cntZero fun q u k => noLong f x i b.1 u (longs q k)
    have vz : cnt (allP A) v = 0 := cntZero fun q u k => (more q u k).2 p i b
    omega
  · intro h
    obtain ⟨p,i,t,k⟩ := cntPos h
    by_contra! bad
    obtain ⟨q,y,n⟩ := alt (show 2 ≤ cnt (allP A) (active L E) by omega) p
    exact noExtend f x i t.1 (mem_filter.mp y).1 (mem_filter.mp y).2 n k
  · intro h
    have q : Quiet A L E := by
      rcases h with y|⟨y,h⟩
      · by_cases g : 0 < cnt (allP A) l
        · obtain ⟨p,i,k⟩ := cntPos g
          exact quietLong f x i (longs p k)
        obtain ⟨p,i,k⟩ := cntPos (show 0 < cnt (allP A) v by omega)
        exact (more p i k).1
      obtain ⟨p,i,k⟩ := cntPos (show 0 < cnt (allP A) (active L E) by omega)
      exact quietMate f x i k (by omega)
    exact ⟨(fromQuiet f x q).1,fun g => (fromQuiet f x q).2 (by omega)⟩
  · intro h
    have y := manyCount f x (by omega)
    omega

end
end BES.Revision.Return
end
