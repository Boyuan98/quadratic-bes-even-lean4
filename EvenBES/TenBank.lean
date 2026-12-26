module
public import TenToll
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

def factor (m : ℕ) := 2*Rec.cumulative (3*m)+1
def bank (Ξ : Finset (Model m L)) (C E : Finset (Fam α)) (p : Finset α) :=
  if p ∈ near L then if p ∈ shadow L ∨ ¬ Can L p then 0 else 300
  else (cap m L C E p - low Ξ C E p)*factor m
def point (t : Model m L) (U : Shape) := t.pair (key U)
def Billable (t : Model m L) (U : Shape) :=
  t.Req U U.card ∧ 2 ≤ U.card ∧ (U.card = 2 → t.ok (key U))
def high (t : Model m L) := ((BES.Tree.forest (3*m)).filter t.Billable).image t.point
def small (t : Model m L) := locks (t.R ∪ t.D)
def pot (Ξ : Finset (Model m L)) (C E : Finset (Fam α)) (t : Model m L) :=
  ∑ p ∈ t.high, bank Ξ C E p
def coins (Ξ : Finset (Model m L)) (C E : Finset (Fam α)) (t : Model m L) :=
  (∑ p ∈ t.small, low Ξ C E p)*factor m + pot Ξ C E t
lemma bill (w : t.Req U j) (l : 2 ≤ j) (o : j = 2 → t.ok (key U)) : t.Billable U :=
  by unfold Billable;rw [(qry.mp w.1).1.2];exact ⟨w,l,o⟩
lemma highMem : p ∈ t.high ↔ ∃ U, t.Billable U ∧ t.point U = p := by
  simp only [high,mem_image,mem_filter]
  refine ⟨by rintro ⟨U,⟨_,b⟩,e⟩;exact ⟨U,b,e⟩,?_⟩
  rintro ⟨U,b,e⟩
  exact ⟨U,⟨fstMem.mpr ⟨b.1.key,b.1.2.1⟩,b⟩,e⟩

lemma Billable.two (b : t.Billable U) (e : U.card=2) : 2 ≤ (Tree.pack t.ok 2).card := by
  have g := b.1.key
  have v := (qry.mp b.1.1).2
  rw [← e]
  refine card_le_card (inPack g.1 ?_ le_rfl)
  intro p m
  by_cases n : p = key U
  · rw [n];exact b.2.2 e
  exact v _ (mem_erase.mpr ⟨n,m⟩)

lemma disHigh (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) (c : coherent Ξ) :
    (Ξ : Set (Model m L)).PairwiseDisjoint high := by
  intro t x v y n
  apply disjoint_left.mpr
  intro p b d
  obtain ⟨U,g,rfl⟩ := highMem.mp b
  obtain ⟨J,k,e⟩ := highMem.mp d
  have ne : t.D ≠ v.D := fun r => n (c x y r)
  rcases le_total U.card J.card with l|l
  · exact k.1.different g.1 a h hm l ne.symm (fun _ => g.two) e
  exact g.1.different k.1 a h hm l ne (fun _ => k.two) e.symm

lemma disSmall (a : Clean L) (c : coherent Ξ) :
    (Ξ : Set (Model m L)).PairwiseDisjoint small := by
  intro t x v y n
  apply disjoint_left.mpr
  intro p b d
  have e := sameLock a (firstBox a t.first).1 (firstBox a v.first).1 b (lock d) (.inr rfl)
  have ne : t.D ≠ v.D := fun r => n (c x y r)
  obtain ⟨u,m⟩ := (diaBox a t.first.2.1).t.1
  have j := t.first.2.1
  have g := v.first.1
  have r : t.D ≠ v.R := by intro k;have := j.2;rw [k,g.2] at this;contradiction
  have o : u ∈ v.R ∪ v.D := e ▸ mem_union_right _ m
  exact disjoint_left.mp (disjoint_union_right.mpr ⟨apart a.a j.1 g.1 r,
    apart a.a j.1 v.first.2.1.1 ne⟩) m o

lemma income (a : Clean L) (h : Ordinary m L) (t : Model m L)
    (s : Finset Shape) (u : ∀ I ∈ s, t.Billable I) :
    (∑ I ∈ s, bank Ξ C E (t.point I)) ≤ pot Ξ C E t := by
  have d : Set.InjOn t.point s := fun _ x _ y e => (u _ x).1.unique (u _ y).1 a h e
  have sub : s.image t.point ⊆ t.high := by
    intro p z
    obtain ⟨I,x,rfl⟩ := mem_image.mp z
    exact highMem.mpr ⟨_,u _ x,rfl⟩
  exact (sum_image d (f:=bank Ξ C E)).symm.le.trans (sum_le_sum_of_subset sub)

lemma Req.pay (w : t.Req U j) (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (l : 2 ≤ j) (y : t.ok (Tree.key U)) : bank Ξ C E (t.point U) = 300 := by
  obtain ⟨d,k⟩ := t.spec y
  have n : t.point U ∈ near L := nr.mpr (.inr ((diaBox a d).wit (mem_sdiff.mp k).1))
  rw [bank,ite_eq_left n,ite_eq_right (show ¬ (t.point U ∈ shadow L ∨ ¬ Can L (t.point U)) from
    fun q => q.elim (w.shadowFree a h hm l) (fun z => z y))]

lemma Req.missingPay (w : t.Req U j) (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (c : coherent Ξ) (x : t ∈ Ξ) (f : Guard L C E) (l : 3 ≤ j)
    (n : t.point U ∉ near L) : charge j * factor m ≤ bank Ξ C E (t.point U) := by
  rw [bank,ite_eq_right n]
  apply Nat.mul_le_mul_right
  by_cases e : j=3
  · subst j
    have := longRoom (Ξ:=Ξ) a h f (w.long a h) n
    change low Ξ C E (t.point U) + 30 ≤ cap m L C E (t.point U) at this
    rw [show charge 3 = 30 by rfl];omega
  have k : ¬ early Ξ (t.point U) := by
    rintro ⟨v,y,J,z,o⟩
    by_cases r : t.D = v.D
    · have b := c x y r
      subst v
      have eq := z.unique w a h o
      have := (qry.mp z.1).1.2
      have := (qry.mp w.1).1.2
      subst J;omega
    exact w.different z a h hm (by omega) r (by omega) o.symm
  rw [low,ite_eq_right (fun b => k b.1),Nat.sub_zero,charge,ite_eq_right (by omega),ite_eq_right e,
    cap,ite_eq_right n]
  by_cases b : Three L (t.point U) (mark L (t.point U))
  · have ex := w.threeExt a h hm (by omega) b.1 (lock b.2)
    rw [ite_eq_left b,ite_eq_right (fun o => o.2 ex)];decide
  rw [ite_eq_right b,tailFee]
  split
  · decide
  next v =>
    by_cases y : Witness L (t.point U) 3
    · obtain ⟨S,s,z⟩ := getBox y
      have k := notNearLock a.a s z (fun m => n (nearMono s.sub m))
      exact (b (by rw [markEq a s k];exact ⟨s,k⟩)).elim
    have u : Deep m L (t.point U) := ⟨n,y,v,_,by omega,w.tall a h hm (by omega)⟩
    rw [fee,ite_eq_left u]

end Model
end
end BES.Ten
end
