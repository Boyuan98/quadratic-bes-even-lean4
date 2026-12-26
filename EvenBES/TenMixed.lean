module
public import TenFull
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

lemma primaryOff (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (x : First L R D) (ne : D ≠ t.D) (s : runs t.ok n) (l : n ≤ 3*m) :
    Disjoint D (t.zone n) := by
  obtain ⟨u,rfl',_⟩ := modelExists a x m
  have d := apartArms a h hm (show u.D ≠ t.D by rwa [rfl'])
    (show runs u.ok 1 from fun _ _ _ => by omega) s (by omega) l
  have sub : D ⊆ u.arms 1 := by
    have k : Tree.seed ∈ Tree.pack u.ok 1 :=
      inPack rootMain.1 (d:=u.ok) (by simpa [Tree.OK] using u.seedOK) le_rfl (mem_singleton_self _)
    intro e i
    exact mem_biUnion.mpr ⟨Tree.seed,k,by rwa [u.startD a,rfl']⟩
  exact disjoint_union_right.mpr ⟨Disjoint.mono_left sub (armRoot a t u 1).symm,Disjoint.mono_left sub d⟩

def mix (t : Model m L) (B : Fam α) := t.R ∪ t.D ∪ B
structure Cross (t : Model m L) (B : Fam α) : Prop where
  b : First L t.R B
  ne : B ≠ t.D
  big : t.Big

lemma Cross.five (c : t.Cross B) (a : Clean L) :
    Box L (t.mix B) 5 ∧ 4 ≤ (locks (t.mix B)).card := by
  have g := (firstBox a t.first).1
  have y := (firstBox a c.b).1
  have dis : Disjoint (t.R ∪ t.D) B := disjoint_union_left.mpr
    ⟨apart a.a t.first.1.1 c.b.2.1.1 (by
      intro e;have := t.first.1.2;rw [e,c.b.2.1.2] at this;contradiction),
    apart a.a t.first.2.1.1 c.b.2.1.1 c.ne.symm⟩
  obtain ⟨p,u,v⟩ := c.b.2.2
  have x := (Box.add a.a g (diaBox a c.b.2.1) dis (by decide)
    (allMono subset_union_left (show p ∈ allP t.R from (mem_filter.mp v).1)) (mem_sdiff.mp u).1).1
  refine ⟨x,twoLocks a x (center g subset_union_left)
    (center y (union_subset (subset_union_left.trans subset_union_left) subset_union_right)) ?_⟩
  intro e
  obtain ⟨q,k⟩ := (diaBox a c.b.2.1).t.1
  rw [e] at dis
  exact disjoint_left.mp dis (mem_union_right _ k) k

lemma Cross.extend (c : t.Cross B) (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) :
    t.mix B ∈ pool L ∧ Box L (t.zone 2 ∪ B) 9 ∧ t.mix B ⊆ t.zone 2 ∪ B := by
  have v := t.validPack (show 2 ≤ 3*m by omega)
  have l := c.big.num
  have d := primaryOff a h hm c.b c.ne (show runs t.ok 2 from c.big.down (by decide)) (by omega)
  have b := (realize a h v (by omega)).box
  rw [l] at b
  obtain ⟨p,u,w⟩ := c.b.2.2
  have q := (Box.add a.a b (diaBox a c.b.2.1) d.symm (by decide)
    (allMono subset_union_left (show p ∈ allP t.R from (mem_filter.mp w).1)) (mem_sdiff.mp u).1).1
  have k : ({Tree.seed} : Shape) ⊆ Tree.pack t.ok 2 :=
    inPack rootMain.1 (by simpa [Tree.OK] using t.seedOK) (by decide)
  have e : t.sys {Tree.seed} = t.R ∪ t.D := by simp [sys,t.startD a]
  have i : t.R ∪ t.D ⊆ t.zone 2 := e ▸ t.mono k
  refine ⟨?_,q,union_subset_union i Subset.rfl⟩
  obtain ⟨f,_,o,r⟩ := ladder v.1 rootMain.1 k
  have z := r 2 (by decide) (by omega)
  have s := (realize a h (v.part (o 2).2.1 (o 2).2.2) (by omega)).box
  rw [z] at s
  have g : t.R ∪ t.D ⊆ t.sys (f 2) := e ▸ t.mono (o 2).1
  apply pooled a (c.five a).1 s (firstBox a t.first).1 subset_union_left g
  intro eq
  have sub : B ⊆ t.sys (f 2) := eq ▸ (show B ⊆ t.mix B from subset_union_right)
  obtain ⟨y,m⟩ := (diaBox a c.b.2.1).t.1
  exact disjoint_left.mp d m (t.mono (o 2).2.1 (sub m))

lemma Cross.available (c : t.Cross B) (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (x : p ∈ locks (t.mix B)) :
    Long L p ∧ (p ∈ near L → Can L p) := by
  obtain ⟨y,g,s⟩ := c.extend a h hm
  have b := (c.five a).1
  refine ⟨⟨_,b,x,(mem_filter.mp y).2.2 _ x⟩,fun n => ?_⟩
  by_contra z
  obtain ⟨T,w,k,r⟩ := obstacle a (freeShadow a b x (.inr rfl)) z n
  have d := apart a.a w c.b.2.1.1 (by
    intro e;rw [e,c.b.2.1.2] at k;contradiction)
  exact Box.forbid a.a (show Box L T 3 from ⟨w.sub,(compBound a w).2.2.1,k⟩) g
    (disjoint_union_right.mpr ⟨zoneT a t 2 w k,d⟩) rfl (mem_powersetCard.mpr (nv r)) (allMono s (lock x))

lemma Cross.money (c : t.Cross B) (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (f : Guard L C E) (x : p ∈ locks (t.mix B)) : 300 ≤ bank Ξ C E p := by
  obtain ⟨g,y⟩ := c.available a h hm x
  by_cases n : p ∈ near L
  · rw [bank,ite_eq_left n,ite_eq_right (not_or.mpr ⟨freeShadow a (c.five a).1 x (.inr rfl),
      not_not.mpr (y n)⟩)]
  rw [bank,ite_eq_right n]
  have l := longRoom (Ξ:=Ξ) a h f g n
  have k : 10 ≤ factor m := by
    have s := (Rec.bounds (3*m) (by omega)).1
    have t' := Nat.factorial_le (show 3 ≤ 3*m by omega)
    rw [show Nat.factorial 3 = 6 from rfl] at t'
    unfold factor;omega
  exact Nat.mul_le_mul (show 30 ≤ cap m L C E p - low Ξ C E p by omega) k

end Model
end
end BES.Ten
end
