module
public import Paper5
@[expose] public section
namespace BES.Six
open Finset Block Chains Reserve TypeA TypeB Incidence Growth GlobalCount Charge LinkCount
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}
variable {C I L : Finset (Fam α)} {M P U Z H E : Fam α}

def NoSix (G : Fam α) := ∀ S ⊆ G, Tight S → S.card ≠ 6

structure Tile (G K F A M : Fam α) : Prop where
  ker : Kernel G K
  core : K ⊆ F
  sole : Sole G F K
  sub : F ⊆ A
  top : A ⊆ G
  ft : Tight F
  atight : Tight A
  fc : F.card = 4
  ac : A.card = 5 ∨ A.card = 7
  mc : M.card = 3
  marks : ∀ p ∈ M, p.card = 2 ∧ p ⊆ V F ∧ p ∉ near G ∧ Forces A p F

def Rich (G K : Fam α) := ∃ F A M, Tile G K F A M
def Nested (G : Fam α) (p : Finset α) :=
  p ∉ near G ∧ ∃ F A, F ⊆ A ∧ A ⊆ G ∧ Tight F ∧ Tight A ∧
    F.card = 4 ∧ (A.card = 5 ∨ A.card = 7) ∧ p.card = 2 ∧ p ⊆ V F

lemma Tile.base (t : Tile G K F A M) (m : p ∈ M) : Forces F p F :=
  fun X h => (t.marks _ m).2.2.2 X (h.trans t.sub)

lemma Tile.piece (t : Tile G K F A M) (m : p ∈ M) (n : q ∈ M) (d : p ≠ q) :
    Piece G F F p q :=
  ⟨t.sub.trans t.top,t.ft,Subset.rfl,t.ft,.inr t.fc,(t.marks _ m).1,(t.marks _ n).1,
   d,(t.marks _ m).2.1,(t.marks _ n).2.1,t.base m,t.base n⟩

def Ways (G S F : Fam α) (p : Finset α) (k x y : ℕ) :=
  ∀ i ≤ x, ∀ j ≤ y, S.card+i+3*j ≤ k →
    ∃ A, Aug G S p F A ∧ A.card = S.card+i+3*j

lemma Tile.steps (t : Tile G K F A M) (m : p ∈ M) (n : q ∈ M) :
    ∃ x y : ℕ, x+y = 1 ∧ ∀ i ≤ x, ∀ j ≤ y, ∃ B, Aug G F p F B ∧ Forces B q F ∧
      B.card = F.card+i+3*j := by
  have base : Aug G F p F F := ⟨Subset.rfl,t.sub.trans t.top,t.ft,t.base m⟩
  have top : Aug G F p F A := ⟨t.sub,t.top,t.atight,(t.marks _ m).2.2.2⟩
  have fc := t.fc
  rcases t.ac with z|z
  · refine ⟨1,0,rfl,?_⟩
    intro i u j v
    by_cases h : i=0
    · exact ⟨F,base,t.base n,by omega⟩
    exact ⟨A,top,(t.marks _ n).2.2.2,by omega⟩
  refine ⟨0,1,rfl,?_⟩
  intro i u j v
  by_cases h : j=0
  · exact ⟨F,base,t.base n,by omega⟩
  exact ⟨A,top,(t.marks _ n).2.2.2,by omega⟩

variable {f g m : Fam α → Fam α}
def Run (G : Fam α) (I : Finset (Fam α)) (f m : Fam α → Fam α) (P : Fam α)
    (k n x y : ℕ) := ∃ S K p, K ∈ I ∧ p ∈ P ∧ p ∈ m K ∧ S.card = 4*n ∧
      x+y=n ∧ f K ⊆ S ∧ Ways G S (f K) p k x y

lemma exactBan (a : Adm k G) {n x y : ℕ} (r : Run G I f m P k n x y)
    {i j : ℕ} (u : i ≤ x) (v : j ≤ y) (e : 4*n+i+3*j=k) : False := by
  obtain ⟨S,K,p,_,_,_,c,_,_,w⟩ := r
  obtain ⟨A,z,b⟩ := w i u j v (by omega)
  have := (a.2 _ z.sub z.tight.1 (by omega)).2 (by omega)
  have := z.tight.2
  omega

lemma extendRun (a : Adm k G) (tiles : ∀ K ∈ I, Tile G K (f K) (g K) (m K))
    (left : ∀ K ∈ I, ∀ p, ∃ q ∈ P, q ∈ m K ∧ p ≠ q)
    (right : ∀ p ∈ P, ∀ K, ∃ J ∈ I, p ∈ m J ∧ J ≠ K)
    {n x y : ℕ} (r : Run G I f m P k n x y) (b : 4*(n+1) ≤ k) :
    ∃ x' y', x ≤ x' ∧ y ≤ y' ∧ Run G I f m P k (n+1) x' y' := by
  obtain ⟨S,K,p,h,u,v,c,xy,core,w⟩ := r
  obtain ⟨J,l,z,d⟩ := right p u K
  obtain ⟨q,o,i,ne⟩ := left J l p
  have t := tiles K h
  have j := tiles J l
  have piece := j.piece z i ne
  obtain ⟨A,aug,sz⟩ := w 0 (by omega) 0 (by omega) (by omega)
  have eq := eq_of_subset_of_card_le aug.old (by omega)
  subst A
  have out : ¬ f K ⊆ f J := fun inc => d (j.sole K (t.core.trans inc) t.ker).symm
  have pin := (t.marks _ v).2.1.trans (monoV core)
  have fc := j.fc
  have dis := exclude a aug.sub piece.sub aug.tight j.ft pin piece.pin aug.force out (by omega)
  have size := card_union_of_disjoint dis
  obtain ⟨s,r,sr,opts⟩ := j.steps z i
  refine ⟨x+s,y+r,by omega,by omega,S ∪ f J,J,q,l,o,i,by omega,by omega,subset_union_right,?_⟩
  intro e he d hd lim
  obtain ⟨X,Xa,Xc⟩ := w (min x e) (by omega) (min y d) (by omega) (by omega)
  obtain ⟨Y,Ya,Q,Yc⟩ := opts (e-x) (by omega) (d-y) (by omega)
  obtain ⟨sep,res,_⟩ := merge a pin core t.ft.1 piece dis Xa Ya Q (by omega)
  exact ⟨_,res,by rw [card_union_of_disjoint sep];omega⟩

theorem forest (a : Adm k G) (hk : 12 ≤ k) (six : 6 ∣ k)
    (tiles : ∀ K ∈ I, Tile G K (f K) (g K) (m K))
    (np : P.Nonempty) (lo : ∀ K ∈ I, 2 ≤ deg (fun K p => p ∈ m K) P K)
    (hi : ∀ p ∈ P, 2 ≤ deg (flip (fun K p => p ∈ m K)) I p) : False := by
  have left : ∀ K ∈ I, ∀ p, ∃ q ∈ P, q ∈ m K ∧ p ≠ q := by
    intro K u p
    obtain ⟨q,r,d,h,i,v,w⟩ := high (lo K u)
    by_cases e : p=q
    · exact ⟨r,i,w,e.symm ▸ d⟩
    exact ⟨q,h,v,e⟩
  have right : ∀ p ∈ P, ∀ K, ∃ J ∈ I, p ∈ m J ∧ J ≠ K := by
    intro p u K
    obtain ⟨J,L,d,h,i,v,w⟩ := high (hi p u)
    by_cases e : J=K
    · exact ⟨L,i,w,fun z => d (e.trans z.symm)⟩
    exact ⟨J,h,v,e⟩
  have start : ∀ n, 1 ≤ n → 4*n ≤ k → ∃ x y, Run G I f m P k n x y := by
    intro n pos
    induction n,pos using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨p,u⟩ := np
      obtain ⟨K,_,_,h,_,v,_⟩ := high (hi p u)
      obtain ⟨x,y,e,o⟩ := (tiles K h).steps v v
      refine ⟨x,y,f K,K,p,h,u,v,(tiles K h).fc,e,Subset.rfl,?_⟩
      intro i l j r _
      obtain ⟨A,g,_,c⟩ := o i l j r
      exact ⟨A,g,c⟩
    | succ n _ ih =>
      intro b
      obtain ⟨x,y,r⟩ := ih (by omega)
      obtain ⟨i,j,_,_,z⟩ := extendRun a tiles left right r b
      exact ⟨i,j,z⟩
  by_cases z : k%4=0
  · obtain ⟨x,y,r⟩ := start (k/4) (by omega) (by omega)
    exact exactBan a r (i:=0) (j:=0) (by omega) (by omega) (by omega)
  obtain ⟨x,y,r⟩ := start ((k-6)/4) (by omega) (by omega)
  have e : x+y=(k-6)/4 := by obtain ⟨_,_,_,_,_,_,_,e,_⟩ := r;exact e
  by_cases t : 2 ≤ y
  · exact exactBan a r (i:=0) (j:=2) (by omega) t (by omega)
  obtain ⟨i,j,l,_,s⟩ := extendRun a tiles left right r (by omega)
  exact exactBan a s (i:=2) (j:=0) (by omega) (by omega) (by omega)
end BES.Six
end
