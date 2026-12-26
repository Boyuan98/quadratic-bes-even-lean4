module
public import GlobalCount
public import Lemma56
@[expose] public section
namespace BES.Charge
open Finset Block Chains Reserve TypeA TypeB Incidence GlobalCount Growth
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}
variable {I L : Finset (Fam α)}

def Shut (G : Fam α) (I : Finset (Fam α)) :=
  ∀ p ∈ I.biUnion near, p ∈ shadow G → ∃ B ∈ I, p ∈ shadow B

def Linked (I : Finset (Fam α)) := ∀ L ⊆ I, L.Nonempty → L ≠ I →
    ¬ Disjoint (L.biUnion near) ((I \ L).biUnion near)

lemma shortTip (m : p ∈ near D) (n : p ∉ shadow D) :
    ∃ Y ⊆ D, Tight Y ∧ Y.card = 2 ∧ p ⊆ V Y ∧ p ∉ shadow Y := by
  rcases nr.mp m with ⟨pc,U,v,_,c,i⟩|⟨_,U,v,t,c,i⟩
  · obtain ⟨e,rfl⟩ := card_eq_one.mp c
    rw [singleV] at i
    exact (n (sh.mpr ⟨pc,e,singleton_subset_iff.mp v,i⟩)).elim
  exact ⟨U,v,t,c,i,fun h => n (shadowMono v h)⟩

lemma link (a : Adm k G) (b : Component G B) (d : Component G D) (ne : B ≠ D)
    (m : p ∈ near B) (n : p ∈ near D) (choice : p ∈ shadow G → p ∈ shadow B) :
    ∃ X Y, Link G B D X Y p := by
  have nd : p ∉ shadow D := fun x => ne (unique b d (choice (shadowMono d.sub x)) x)
  obtain ⟨Y,y,t,c,i,o⟩ := shortTip n nd
  by_cases g : p ∈ shadow G
  · obtain ⟨pc,e,w,r⟩ := sh.mp (choice g)
    exact ⟨{e},Y,b,d,ne,singleton_subset_iff.mpr w,y,singleT (a.1 _ (b.sub w)),t,
      pc,by rwa [singleV],i,.inl (card_singleton e),c,o⟩
  obtain ⟨X,x,u,v,j,_⟩ := shortTip m (fun z => g (shadowMono b.sub z))
  exact ⟨X,Y,b,d,ne,x,y,u,t,(nv m).2,j,i,.inr ⟨v,g⟩,c,o⟩

def Through (G B D : Fam α) := ∃ p, Component G B ∧ Component G D ∧ p ∈ near B ∧ p ∈ near D
lemma path (h : Through G B D) : (allPairs G).Reachable (.inl B) (.inl D) := by
  obtain ⟨p,b,d,m,n⟩ := h
  have l : (allPairs G).Adj (.inl B) (.inr p) := ⟨b,m⟩
  have r : (allPairs G).Adj (.inr p) (.inl D) := ⟨d,n⟩
  exact l.reachable.trans r.reachable

lemma cut (sub : I ⊆ branches G) (con : Linked I)
    (s : L ⊆ I) (n : L.Nonempty) (ne : L ≠ I) :
    ∃ B ∈ L, ∃ D ∈ I, D ∉ L ∧ Through G B D := by
  obtain ⟨p,x,y⟩ := not_disjoint_iff.mp (con L s n ne)
  obtain ⟨B,b,m⟩ := mem_biUnion.mp x
  obtain ⟨D,d,u⟩ := mem_biUnion.mp y
  obtain ⟨v,w⟩ := mem_sdiff.mp d
  exact ⟨B,b,D,v,w,p,branchMem.mp (sub (s b)),branchMem.mp (sub v),m,u⟩

lemma third (sub : I ⊆ branches G) (con : Linked I) (big : 3 ≤ I.card)
    (b : B ∈ I) (d : D ∈ I) (u : Through G B D) :
    ∃ E, (allPairs G).Reachable (.inl B) (.inl E) ∧ E ≠ B ∧ E ≠ D := by
  have i : ({B,D} : Finset (Fam α)) ⊆ I := insert_subset b (singleton_subset_iff.mpr d)
  have e : ({B,D} : Finset (Fam α)) ≠ I := by
    intro eq
    rw [← eq] at big
    have := card_insert_le B ({D} : Finset (Fam α))
    rw [card_singleton] at this
    omega
  obtain ⟨H,m,E,_,w,z⟩ := cut sub con i (by simp) e
  simp only [mem_insert,mem_singleton,not_or] at m w
  refine ⟨E,?_,w⟩
  rcases m with rfl|rfl
  · exact path z
  exact (path u).trans (path z)

lemma disjointEdges (a : Adm k G) (s : L ⊆ branches G) (d : Component G D)
    (out : D ∉ L) : Disjoint D (L.biUnion id) := by
  apply disjoint_left.mpr
  intro e m h
  obtain ⟨B,b,v⟩ := mem_biUnion.mp h
  exact disjoint_left.mp (apart a d (branchMem.mp (s b)) (fun eq => out (eq.symm ▸ b))) m v

lemma growOne (a : Adm k G) (sub : I ⊆ branches G) (closed : Shut G I)
    (con : Linked I) (big : 3 ≤ I.card) (s : L ⊆ I) (n : L.Nonempty) (ne : L ≠ I) :
    ∃ D ∈ I, D ∉ L ∧ ∃ K, Active G K ∧ K ⊆ (insert D L).biUnion id ∧ ¬ K ⊆ L.biUnion id := by
  obtain ⟨B,b,D,d,out,p,cb,cd,x,y⟩ := cut sub con s n ne
  have choice : ∃ H ∈ I, ∃ J ∈ I, H ≠ J ∧ p ∈ near H ∧ p ∈ near J ∧
      (p ∈ shadow G → p ∈ shadow H) ∧ ((H ∈ L ∧ J ∉ L) ∨ (J ∈ L ∧ H ∉ L)) := by
    by_cases t : p ∈ shadow G
    · obtain ⟨H,h,v⟩ := closed p (mem_biUnion.mpr ⟨B,s b,x⟩) t
      have z := shNear (tripleSub a (branchMem.mp (sub h)).sub) v
      by_cases u : H ∈ L
      · exact ⟨H,h,D,d,fun eq => out (eq ▸ u),z,y,fun _ => v,.inl ⟨u,out⟩⟩
      exact ⟨H,h,B,s b,fun eq => u (eq.symm ▸ b),z,x,fun _ => v,.inr ⟨b,u⟩⟩
    exact ⟨B,s b,D,d,fun eq => out (eq ▸ b),x,y,fun m => (t m).elim,.inl ⟨b,out⟩⟩
  obtain ⟨H,h,J,j,diff,i,v,w,r⟩ := choice
  have ch := branchMem.mp (sub h)
  have cj := branchMem.mp (sub j)
  obtain ⟨X,Y,l⟩ := link a ch cj diff i v w
  obtain ⟨E,u,eh,ej⟩ := third sub con big h j ⟨p,ch,cj,i,v⟩
  have active : Active G (X ∪ Y) := ⟨H,J,X,Y,p,E,l,rfl,u,eh,ej⟩
  rcases r with ⟨m,o⟩|⟨m,o⟩
  · refine ⟨J,j,o,_,active,union_subset
      (l.x.trans (subset_biUnion_of_mem id (mem_insert_of_mem m)))
      (l.y.trans (subset_biUnion_of_mem id (mem_insert_self _ _))),?_⟩
    obtain ⟨e,g⟩ := l.ty.1
    exact fun z => disjoint_left.mp (disjointEdges a (s.trans sub) cj o) (l.y g) (z (mem_union_right _ g))
  refine ⟨H,h,o,_,active,union_subset
    (l.x.trans (subset_biUnion_of_mem id (mem_insert_self _ _)))
    (l.y.trans (subset_biUnion_of_mem id (mem_insert_of_mem m))),?_⟩
  obtain ⟨e,g⟩ := l.tx.1
  exact fun z => disjoint_left.mp (disjointEdges a (s.trans sub) ch o) (l.x g) (z (mem_union_left _ g))


def Pays (G : Fam α) (I C : Finset (Fam α)) : Prop :=
  ∀ K ∈ C, Active G K ∧ K ⊆ I.biUnion id

lemma spanning (a : Adm k G) (sub : I ⊆ branches G) (closed : Shut G I)
    (con : Linked I) (big : 3 ≤ I.card) :
    ∃ C, Pays G I C ∧ I.card ≤ C.card + 1 := by
  let P := fun L : Finset (Fam α) => L.Nonempty ∧ ∃ C, Pays G L C ∧ L.card ≤ C.card+1
  obtain ⟨B,h⟩ := card_pos.mp (show 0 < I.card by omega)
  have seed : ∃ L ⊆ I, P L := ⟨{B},singleton_subset_iff.mpr h,by simp,∅,by simp [Pays],by simp⟩
  obtain ⟨L,s,⟨n,C,y,c⟩,mx⟩ := largest P seed
  by_cases eq : L = I
  · subst L; exact ⟨C,y,c⟩
  obtain ⟨D,m,o,K,z,u,v⟩ := growOne a sub closed con big s n eq
  have out : K ∉ C := fun i => v (y K i).2
  have pay : Pays G (insert D L) (insert K C) := by
    intro H r
    rcases mem_insert.mp r with rfl|i
    · exact ⟨z,u⟩
    exact ⟨(y H i).1,(y H i).2.trans (biUnion_subset_biUnion_of_subset_left id (subset_insert _ _))⟩
  have b := mx _ (insert_subset m s) ⟨by simp,_,pay,by
    rw [card_insert_of_notMem o,card_insert_of_notMem out];omega⟩
  rw [card_insert_of_notMem o] at b
  omega

lemma shutPart (a : Adm k G) (sub : I ⊆ branches G) (closed : Shut G I)
    (s : L ⊆ I) (sep : Disjoint (L.biUnion near) ((I \ L).biUnion near)) : Shut G L := by
  intro p m h
  obtain ⟨B,b,y⟩ := closed p (biUnion_subset_biUnion_of_subset_left near s m) h
  by_cases u : B ∈ L
  · exact ⟨B,u,y⟩
  exact (disjoint_left.mp sep m (mem_biUnion.mpr ⟨B,mem_sdiff.mpr ⟨b,u⟩,
    shNear (tripleSub a (branchMem.mp (sub b)).sub) y⟩)).elim

theorem charge (a : Adm k G) (hk : 2 ≤ k) (sub : I ⊆ branches G) (closed : Shut G I) :
    ∃ C, Pays G I C ∧ 6*(∑ B ∈ I, B.card) ≤ 2*(I.biUnion near).card + I.card + C.card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|n
    · exact ⟨∅,by simp [Pays],by simp⟩
    by_cases con : Linked I
    · have m := incidences a hk I sub (I.biUnion near)
        (fun _ h => subset_biUnion_of_mem near h) n
      have bound : ∑ B ∈ I, 3*B.card ≤ ∑ B ∈ I, (near B).card := by
        apply sum_le_sum
        intro B h
        have b := branchMem.mp (sub h)
        exact (branchCount a b.conn b.sub (small a b hk).1.le).2.2
      rw [← mul_sum] at bound
      by_cases big : 3 ≤ I.card
      · obtain ⟨C,p,z⟩ := spanning a sub closed con big
        exact ⟨C,p,by omega⟩
      exact ⟨∅,by simp [Pays],by omega⟩
    unfold Linked at con
    push Not at con
    obtain ⟨L,s,l,ne,sep⟩ := con
    have diff : I \ (I \ L) = L := by ext; simp; grind
    have smallL : L ⊂ I := ⟨s,fun h => ne (Subset.antisymm s h)⟩
    have smallR : I \ L ⊂ I := by
      obtain ⟨B,b⟩ := l
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (s b))).2 b⟩
    obtain ⟨C,y,c⟩ := ih L smallL (s.trans sub) (shutPart a sub closed s sep)
    obtain ⟨E,z,e⟩ := ih _ smallR (sdiff_subset.trans sub)
      (shutPart a sub closed sdiff_subset (by rw [diff];exact sep.symm))
    have d : Disjoint C E := by
      apply disjoint_left.mpr
      intro K i j
      have pos : 0 < K.card := by have := ksize a (activeKernel (y K i).1);omega
      obtain ⟨f,m⟩ := card_pos.mp pos
      obtain ⟨B,b,v⟩ := mem_biUnion.mp ((z K j).2 m)
      obtain ⟨r,o⟩ := mem_sdiff.mp b
      exact disjoint_left.mp (disjointEdges a (s.trans sub) (branchMem.mp (sub r)) o) v ((y K i).2 m)
    refine ⟨C ∪ E,?_,?_⟩
    · intro K i
      rcases mem_union.mp i with m|m
      · exact ⟨(y K m).1,(y K m).2.trans (biUnion_subset_biUnion_of_subset_left id s)⟩
      exact ⟨(z K m).1,(z K m).2.trans (biUnion_subset_biUnion_of_subset_left id sdiff_subset)⟩
    have eq : I.biUnion near = L.biUnion near ∪ (I \ L).biUnion near := by
      rw [← union_biUnion,union_sdiff_of_subset s]
    have total := sum_sdiff s (f := fun B => B.card)
    have count := card_sdiff_add_card_eq_card s
    rw [eq,card_union_of_disjoint sep,card_union_of_disjoint d]
    omega

theorem cost (a : Adm k G) (hk : 2 ≤ k) :
    ∃ C : Finset (Fam α), (∀ K ∈ C, Active G K) ∧
      8*G.card + (near G \ shadow G).card ≤ 3*(near G).card + C.card := by
  rcases G.eq_empty_or_nonempty with rfl|n
  · exact ⟨∅,by simp,by have := card_le_card (show near (∅ : Fam α) \ shadow ∅ ⊆ near ∅ from sdiff_subset);
                         simp only [card_empty];omega⟩
  have closed : Shut G (branches G) := by
    intro p _ m
    obtain ⟨pc,e,h,v⟩ := sh.mp m
    obtain ⟨B,b,u⟩ := componentExists a h
    exact ⟨B,branchMem.mpr b,sh.mpr ⟨pc,e,u,v⟩⟩
  obtain ⟨C,y,b⟩ := charge a hk Subset.rfl closed
  have sub : G ⊆ (branches G).biUnion id := by
    intro e m
    obtain ⟨B,u,v⟩ := componentExists a m
    exact mem_biUnion.mpr ⟨B,branchMem.mpr u,v⟩
  have l : G.card ≤ ∑ B ∈ branches G, B.card := (card_le_card sub).trans (card_biUnion_le)
  have v := card_le_card (show (branches G).biUnion near ⊆ near G from
    biUnion_subset.mpr (fun B m => nearMono (branchMem.mp m).sub))
  have d := card_sdiff_add_card_eq_card (shNear a.1)
  have e := (global a hk n).1
  exact ⟨C,fun K m => (y K m).1,by omega⟩
#print axioms cost
end BES.Charge
end
