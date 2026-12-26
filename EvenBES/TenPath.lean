module
public import TenReal
@[expose] public section
namespace BES.Ten
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}
open BES.Tree
variable {U W₀ P₀ I₀ J₀ : Shape} {x y z : Node}

lemma ladder (g : Good U) (b : Good W₀) (s : W₀ ⊆ U) :
    ∃ f : ℕ → Shape, Monotone f ∧ (∀ i, W₀ ⊆ f i ∧ f i ⊆ U ∧ Good (f i)) ∧
      ∀ i, W₀.card ≤ i → i ≤ U.card → (f i).card = i := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases e : U ⊆ W₀
    · have := card_le_card e
      exact ⟨fun _ => U,monotone_const,fun _ => ⟨s,Subset.rfl,g⟩,fun _ _ _ => by dsimp only;omega⟩
    obtain ⟨x,v,n⟩ := extraLeaf g b ⟨s,e⟩
    have m := (mem_filter.mp v).1
    obtain ⟨f,t,w,y⟩ := ih _ (erase_ssubset m) (eraseLeaf g v).1
      (fun _ h => mem_erase.mpr ⟨by rintro rfl;contradiction,s h⟩)
    have sub (i : ℕ) := (w i).2.1.trans (erase_subset _ _)
    refine ⟨fun i => if i < U.card then f i else U,?_,?_,?_⟩
    · intro i j h
      dsimp only
      split_ifs <;> first | exact t h | exact sub i | exact Subset.rfl | omega
    · intro i
      dsimp only
      split
      · exact ⟨(w i).1,sub i,(w i).2.2⟩
      exact ⟨s,Subset.rfl,g⟩
    intro i h l
    dsimp only
    split
    · exact y i h (by rw [card_erase_of_mem m];omega)
    omega

namespace Model
variable {t : Model m L}
def zone (t : Model m L) (j : ℕ) := t.sys (Tree.pack t.ok j)
def Req (t : Model m L) (U : Shape) (j : ℕ) :=
  U ∈ query t.ok j ∧ j ≤ 3*m ∧ runs t.ok j
lemma Req.key (w : t.Req U j) : main U := (qry.mp w.1).1.1
lemma Req.num (w : t.Req U j) : (prev U).card + 1 = j := w.key.sz.trans (qry.mp w.1).1.2
lemma Req.pred (w : t.Req U j) : prev U ⊆ Tree.pack t.ok (j-1) :=
  inPack w.key.before.1 (qry.mp w.1).2 (by have := w.num;omega)
lemma Req.box (w : t.Req U j) (a : Clean L) (h : Ordinary m L) :
    Box L (t.sys (prev U)) (2*j-1) ∧ t.pair (Tree.key U) ∈ allP (t.sys (prev U)) :=
  t.requestBox a h w.1 w.2.1

lemma Req.path (w : t.Req U j) (a : Clean L) (h : Ordinary m L)
    (l : j-1 ≤ n) (r : n ≤ 3*m) :
    ∃ f : ℕ → Fam α, Monotone f ∧ ∀ i, 2*j-1 ≤ i → i ≤ 1+2*(Tree.pack t.ok n).card →
      i ≤ 12*m → i%2=1 → Box L (f i) i ∧ t.pair (Tree.key U) ∈ allP (f i) ∧
        f i ⊆ t.zone n ∧ t.sys (prev U) ⊆ f i := by
  have v := t.validPack r
  obtain ⟨f,g,b,y⟩ := ladder v.1 w.key.before.1 (w.pred.trans (packingMono l))
  refine ⟨fun i => t.sys (f (i/2)),fun _ _ e => t.mono (g (by omega)),?_⟩
  intro i o u z k
  obtain ⟨s,d,x⟩ := b (i/2)
  have c := y (i/2) (by have := w.num;omega) (by omega)
  have q := (realize a h (v.part d x) (by omega)).box
  rw [show 1+2*(f (i/2)).card = i by omega] at q
  exact ⟨q,allMono (t.mono s) (w.box a h).2,t.mono d,t.mono s⟩

lemma Req.large (w : t.Req U j) (l : 4 ≤ j) :
    reach m (2*j-1) ≤ 1+2*(Tree.pack t.ok (j-1)).card := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Nat.succ_sub_one]
  have := nSuccess t.ok k
  have := largeRows t.seedOK w.2.2 (by omega)
  unfold reach
  split <;> omega

lemma Req.tall (w : t.Req U j) (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) (l : 4 ≤ j) :
    Tall m L (t.pair (Tree.key U)) (2*j-1) := by
  have r := w.2.1
  obtain ⟨f,g,y⟩ := w.path a h le_rfl (by omega)
  refine ⟨by omega,by omega,by omega,f,g,?_⟩
  intro i x z o
  have v := y i x (z.trans (w.large l)) (by unfold reach at z;split at z <;> omega) o
  exact ⟨v.1,v.2.1⟩

lemma Req.zone (w : t.Req U j) (a : Clean L) (h : Ordinary m L)
    (l : j-1 ≤ n) (r : n ≤ 3*m) (y : 2*j-1 ≤ i)
    (z : i ≤ 1+2*(Tree.pack t.ok n).card) (k : i ≤ 12*m) (o : i%2=1) :
    ∃ S, Box L S i ∧ t.pair (Tree.key U) ∈ allP S ∧ S ⊆ t.zone n ∧ t.sys (prev U) ⊆ S := by
  obtain ⟨f,_,b⟩ := w.path a h l r
  exact ⟨_,b i y z k o⟩
end Model

end
end BES.Ten
end
