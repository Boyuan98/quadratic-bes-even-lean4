module
public import TenConflict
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

lemma packReq (s : runs t.ok n) (l : n ≤ 3*m) (y : x ∈ Tree.pack t.ok n) :
    ∃ U j, t.Req U j ∧ key U = x ∧ j ≤ n ∧ j ≤ (Tree.pack t.ok j).card := by
  obtain ⟨I,⟨g,k⟩,z,rfl⟩ := packMem.mp y
  exact ⟨I,I.card,⟨qry.mpr ⟨⟨g,rfl⟩,fun _ b => z _ (mem_erase.mp b).2⟩,k.trans l,s.down k⟩,
    rfl,k,card_le_card (inPack g.1 z le_rfl)⟩

lemma coupled (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (ne : t.D ≠ v.D) (s : runs t.ok n) (r : runs v.ok i) (l : n ≤ 3*m) (k : i ≤ 3*m) (bn : n ≤ j) (bi : i ≤ j) :
    Disjoint (t.arms n) (v.arms i) := by
  induction j generalizing n i with
  | zero =>
    have e : n = 0 := by omega
    simp [e,arms,Tree.pack,BES.Tree.forest]
  | succ k' ih =>
    have d : ∀ u w : ℕ, u ≤ k' → w ≤ k' → runs t.ok u → runs v.ok w →
        u ≤ 3*m → w ≤ 3*m → Disjoint (t.arms u) (v.arms w) :=
      fun _ _ z y a' b' e' f' => ih a' b' e' f' z y
    apply disjoint_left.mpr
    intro e g o
    obtain ⟨p,b,u⟩ := mem_biUnion.mp g
    obtain ⟨q,c,w⟩ := mem_biUnion.mp o
    obtain ⟨I,j,y,rfl,jl,bj⟩ := packReq s l b
    obtain ⟨J,i₀,z,rfl,f,ci⟩ := packReq r k c
    obtain ⟨x,t1⟩ := t.spec (packOK _ _ _ b)
    obtain ⟨x',v1⟩ := v.spec (packOK _ _ _ c)
    have eq : t.piece (key I) = v.piece (key J) := by
      by_contra neq
      exact disjoint_left.mp (apart a.a x.1 x'.1 neq) u w
    rw [eq] at t1
    have pairEq := gapSame a x' t1 v1
    rcases le_total i₀ j with o|o
    · exact y.conflict z a h hm o ne (d _ _ (by omega) (by omega)
        (s.down (by omega)) (fun b x h' => r b x (by omega)) (by omega) (by omega))
        (fun _ eq => eq ▸ ci) pairEq
    exact z.conflict y a h hm o ne.symm (d _ _ (by omega) (by omega)
      (fun b x h' => s b x (by omega)) (r.down (by omega)) (by omega) (by omega)).symm
      (fun _ eq => eq ▸ bj) pairEq.symm


lemma apartArms (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m)
    (ne : t.D ≠ v.D) (s : runs t.ok n) (r : runs v.ok i) (l : n ≤ 3*m) (k : i ≤ 3*m) :
    Disjoint (t.arms n) (v.arms i) :=
  coupled a h hm ne s r l k l k

lemma Req.different (w : t.Req U j) (y : v.Req W₀ i)
    (a : Clean L) (h : Ordinary m L) (hm : 2 ≤ m) (l : i ≤ j)
    (ne : t.D ≠ v.D) (grow : j = 3 → i = 2 → 2 ≤ (Tree.pack v.ok 2).card) :
    t.pair (Tree.key U) ≠ v.pair (Tree.key W₀) := by
  have := w.2.1
  exact w.conflict y a h hm l ne (apartArms a h hm ne (w.2.2.down (by omega))
    (fun b x y' => y.2.2 b x (by omega)) (by omega) (by omega)) grow
end Model
end
end BES.Ten
end
