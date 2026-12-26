module
public import TenLock
@[expose] public section
namespace BES.Ten
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}
open BES.Tree
variable {U W₀ P₀ I₀ J₀ : Shape} {x y z : Node}
namespace Model
variable {t v : Model m L}
variable {Ξ : Finset (Model m L)}

def coherent (Ξ : Finset (Model m L)) := Set.InjOn (fun t : Model m L => t.D) (Ξ : Set (Model m L))
def Guard (L : Fam α) (C E : Finset (Fam α)) :=
  ∀ S, Box L S 3 → ∀ p ∈ locks S, Long L p → ∀ q ∈ locks S, ¬ Own C E q

lemma guardFrame (f : Frame G M L C E) : Guard L C E := by
  rintro S s p x ⟨T,t,k,_⟩ q y ⟨⟨A,u,v⟩,_⟩
  have d : Disjoint S T := by
    by_contra n
    have := card_le_card (forced f.clean.a t s k (lock x) (by decide) (fun o => n o.symm))
    rw [t.c,s.c] at this;omega
  have b := (Box.add f.a (f.aa u) (liftBox s f.ll) (f.al u s.sub) (by decide) v (lock y)).1
  exact Box.forbid f.a b (liftBox t f.ll) (disjoint_union_left.mpr ⟨f.al u t.sub,d⟩) rfl
    (allMono subset_union_right (lock x)) (lock k)

lemma longExt (a : Clean L) (s : Box L S 3) (x : p ∈ locks S) (l : Long L p) : ¬ Ext L S 5 := by
  obtain ⟨T,g,k,y⟩ := l
  rintro ⟨F,b,v⟩
  have e := sameFive a.a g b k (allMono v (lock x)) y
  subst F
  have := card_le_card ((mem_filter.mp k).2 _ v s.t (mem_powersetCard.mp (lock x)).1)
  rw [s.c,g.c] at this;omega

def send75 (C E : Finset (Fam α)) (p q : Finset α) :=
  if Own C E p then if Own C E q ∧ ¬ fast C p then 75 else 0 else 75
def split75 (C E : Finset (Fam α)) (S : Fam α) (p : Finset α) :=
  if h : ∃ q ∈ locks S, p ≠ q then send75 C E p h.choose + (75 - send75 C E h.choose p) else 0
lemma fair75 (C E : Finset (Fam α)) (s : (locks S).card = 2) :
    ∑ p ∈ locks S, split75 C E S p = 150 := by
  have aux : ∀ p q, locks S = {p,q} → p ≠ q →
      split75 C E S p = send75 C E p q + (75-send75 C E q p) := by
    intro p q e n
    have h : ∃ r ∈ locks S, p ≠ r := ⟨q,by simp [e],n⟩
    have uniq : ∀ r ∈ locks S, p ≠ r → r = q := by simp [e]
    rw [split75,dite_eq_left h,uniq _ h.choose_spec.1 h.choose_spec.2]
  obtain ⟨p,q,n,e⟩ := card_eq_two.mp s
  rw [e,sum_pair n,aux p q e n,aux q p (e.trans (pair_comm _ _)) n.symm]
  unfold send75;split_ifs <;> omega

def early (Ξ : Finset (Model m L)) (p : Finset α) :=
  ∃ t ∈ Ξ, ∃ U, t.Req U 2 ∧ t.pair (Tree.key U) = p
def low (Ξ : Finset (Model m L)) (C E : Finset (Fam α)) (p : Finset α) :=
  if early Ξ p ∧ p ∉ near L then
    if Ext L (mark L p) 5 then 150 else split75 C E (mark L p) p
  else 0

lemma Req.startEq (w : t.Req U 2) (a : Clean L) :
    t.sys (prev U) = t.R ∪ t.D := by
  rw [baseOnly w.key.before.1 (by have := w.num;omega)]
  simp [sys,t.startD a]
lemma Req.gap (w : t.Req U 2) (a : Clean L) (h : Ordinary m L) :
    t.pair (Tree.key U) ∈ locks (t.R ∪ t.D) := w.startEq a ▸ w.earlyLock a h (by decide)
lemma earlyThree (a : Clean L) (h : Ordinary m L) (e : early Ξ p) :
    Three L p (mark L p) := by
  obtain ⟨t,_,U,w,rfl⟩ := e
  have b := (firstBox a t.first).1
  rw [markEq a b (w.gap a h)]
  exact ⟨b,w.gap a h⟩

lemma splitTop : split75 C E S p ≤ 150 := by
  unfold split75 send75;split_ifs <;> omega
lemma lowBound (a : Clean L) (h : Ordinary m L) :
    low Ξ C E p ≤ cap m L C E p := by
  unfold low
  split
  next o =>
    have y := earlyThree a h o.1
    rw [cap,ite_eq_right o.2,ite_eq_left y]
    by_cases x : Ext L (mark L p) 5
    · simp [x]
    rw [ite_eq_right x]
    split
    next b =>
      refine le_min splitTop ?_
      unfold split75
      split
      next u =>
        have e : fast C u.choose → oddEnd L C E p :=
          fun z => ⟨⟨b.1.2,y⟩,_,u.choose_spec.1,u.choose_spec.2,z⟩
        have v : active L E p := ⟨b.1.2,y⟩
        simp only [send75,b.1,ite_true,fee,used,v,true_and]
        split_ifs <;> first | omega | grind
      omega
    exact splitTop
  omega

lemma longRoom (a : Clean L) (h : Ordinary m L) (f : Guard L C E)
    (x : Long L p) (n : p ∉ near L) : low Ξ C E p + 30 ≤ cap m L C E p := by
  rw [cap,ite_eq_right n]
  by_cases y : Three L p (mark L p)
  · have g := f _ y.1 p y.2 x
    rw [ite_eq_left y,ite_eq_right (fun b => g p y.2 b.1)]
    rw [low,ite_eq_right (longExt a y.1 y.2 x)]
    unfold split75
    split_ifs with _ u
    all_goals first | omega | simp [send75,g _ u.choose_spec.1,g p y.2]
  rw [ite_eq_right y,tailFee,ite_eq_left x,low,ite_eq_right (fun o => y (earlyThree a h o.1))]

end Model
end
end BES.Ten
end
