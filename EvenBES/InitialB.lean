module
public import Layer
@[expose] public section
namespace BES.Growth
open Finset Block Chains Reserve TypeA TypeB Incidence
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}

-- Keep the original attachment as the only possible exception to the tip rule.
def Provenance (G K F : Fam α) (R : Finset (Fam α)) :=
  ∃ F₀ W q, Initial G K F₀ ∧ F₀ ⊆ F ∧ Attached G K F₀ W q ∧ W ∈ R ∧
    ∀ D ∈ R, D ≠ W → ∃ p ⊆ V F, OptionAt G D p

structure State (G K F : Fam α) (R : Finset (Fam α)) (k : ℕ)  : Prop extends Base G F R k where
  core : K ⊆ F
  sole : Sole G F K
  lo : 4 ≤ F.card
  cap : 1 ≤ mass R ∧ (5 ≤ F.card → F.card ≤ mass R + 2)
  origin : Provenance G K F R
  many : Many F (whole F R) K

def Active (G K : Fam α) := ∃ B D X Y p E, Link G B D X Y p ∧ K = X ∪ Y ∧
    (allPairs G).Reachable (.inl B) (.inl E) ∧ E ≠ B ∧ E ≠ D

lemma activeKernel (h : Active G K) : Kernel G K := by
  obtain ⟨B,D,X,Y,p,_,l,e,_⟩ := h
  exact ⟨B,D,X,Y,p,l,e⟩

lemma startDouble (a : Adm k G) (hk : 8 ≤ k) (l : Link G B D X Y p) (c : X.card = 2) :
    (X ∪ Y).card = 4 ∧ Sole G (X ∪ Y) (X ∪ Y) ∧ Many (X ∪ Y) (X ∪ Y) (X ∪ Y) := by
  have d := Disjoint.mono l.x l.y (apart a l.b l.d l.ne)
  have size := l.dy
  have h := joint a l.tx l.ty (l.x.trans l.b.sub) (l.y.trans l.d.sub)
    d (by omega) l.pc l.px l.py
  have n := (l.kind.resolve_left (by omega)).2
  have fx := shortForce l.tx l.pc (.inr ⟨c,fun m => n (shadowMono h.left m)⟩)
  have fy := shortForce l.ty l.pc (.inr ⟨size,l.tip⟩)
  refine ⟨by rw [card_union_of_disjoint d,c,size],?_,?_⟩
  · intro U u w
    have sz := ksize a w
    have t : Tight U := by
      obtain ⟨_,_,_,_,_,b,rfl⟩ := w
      exact (kernel a hk b).2.1
    have m : ¬ U ⊆ X := fun x => by have := card_le_card x;omega
    have r : ¬ U ⊆ Y := fun y => by have := card_le_card y;omega
    obtain ⟨i,j,v,z⟩ := splitTight a h.left h.right h.s h.t h.bound h.eq h.pc u t m r
    exact Subset.antisymm u (union_subset
      ((fx _ inter_subset_right i v).trans inter_subset_left)
      ((fy _ inter_subset_right j z).trans inter_subset_left))
  obtain ⟨C,e,v⟩ := h.marks a fx Subset.rfl l.px l.tx
  refine ⟨C,by rw [e,c,size],?_⟩
  intro q m
  obtain ⟨⟨pc,u,f⟩,o,_⟩ := v q m
  have ny := (v q m).2.2
  have y := h.rev.mixed a fy ny o
  rw [union_comm Y X] at y
  exact ⟨pc,u,fun A z t i => union_subset (f A z t i) (y A z t i)⟩

lemma startSingle (a : Adm k G) (hk : 8 ≤ k) (l : Link G B D X Y p) (c : X.card = 1)
    (bad : ¬ Disjoint (gaps (X ∪ Y)) (shadow G)) :
    ∃ F, Initial G (X ∪ Y) F ∧ X ∪ Y ⊆ F ∧ F ⊆ G ∧ Tight F ∧ F.card = 4 ∧
      Sole G F (X ∪ Y) ∧ Many F F (X ∪ Y) := by
  obtain ⟨q,m,n⟩ := not_disjoint_iff.mp bad
  obtain ⟨v,pc⟩ := mem_powersetCard.mp (mem_sdiff.mp m).1
  obtain ⟨_,e,g,r⟩ := sh.mp n
  obtain ⟨s,t,_⟩ := kernel a hk l
  obtain ⟨size,z,f⟩ := gapInfo a hk l c
  have o := (mem_sdiff.mp m).2
  have out := noShort (f q m) size.ge
  have d : Disjoint (X ∪ Y) {e} := by
    have ne : e ∉ X ∪ Y := fun u => o (sh.mpr ⟨pc,e,u,r⟩)
    simpa using ne
  have y : q ⊆ V {e} := by rwa [singleV]
  have h := joint a t (singleT (a.1 e g)) s (singleton_subset_iff.mpr g)
    d (by rw [card_singleton];omega) pc v y
  have so : Sole G (X ∪ Y) (X ∪ Y) := by
    intro H u w
    have := ksize a w
    exact eq_of_subset_of_card_le u (by omega)
  have i := card_le_card (subset_inter v y)
  have full := (glue a s h.right t h.t d (by rw [card_singleton];omega) (by omega)).1
  refine ⟨_,.inr ⟨e,g,q,pc,v,r,o,rfl⟩,subset_union_left,union_subset s h.right,full,
    by rw [card_union_of_disjoint d,size,card_singleton],
    h.sole a out (by simp) so,?_⟩
  obtain ⟨C,b,u⟩ := h.marks a (f q m) Subset.rfl v t
  obtain ⟨w,mw,ne⟩ := TypeA.two (M := fun _ : Unit => gaps (X ∪ Y)) (i := ()) z q
  have j := mem_powersetCard.mp (mem_sdiff.mp mw).1
  have no : w ∉ C := fun k => (u w k).2.1 j.1
  refine ⟨insert w C,by rw [card_insert_of_notMem no,b,size,card_singleton],?_⟩
  rw [forall_mem_insert]
  exact ⟨⟨j.2,j.1.trans (monoV subset_union_left),h.preserve a j.1
    (fun x => ne (h.only j.1 x j.2).symm) (f w mw)⟩,fun p hp => (u p hp).1⟩


lemma initial (a : Adm k G) (hk : 8 ≤ k) (active : Active G K) (bad : ¬ Qualifies G K) :
    ∃ F R, State G K F R k := by
  obtain ⟨B,D,X,Y,p,E,l,rfl,r,eb,ed⟩ := active
  obtain ⟨s,t,_⟩ := kernel a hk l
  have prep : ∃ F, Initial G (X ∪ Y) F ∧ X ∪ Y ⊆ F ∧ F ⊆ G ∧ Tight F ∧ F.card = 4 ∧
      Sole G F (X ∪ Y) ∧ Many F F (X ∪ Y) := by
    rcases l.kind with c|⟨c,_⟩
    · exact startSingle a hk l c (fun d => bad ⟨B,D,X,Y,p,E,l,c,rfl,r,eb,ed,d⟩)
    obtain ⟨v,w,u⟩ := startDouble a hk l c
    exact ⟨_,.inl rfl,Subset.rfl,s,t,v,w,u⟩
  obtain ⟨F,i,u,sub,ft,size,so,C,cc,many⟩ := prep
  obtain ⟨W,q,w,y⟩ := lemma53 a hk l r eb ed i
  have old : q ∈ near F := by
    apply nearMono u
    rcases y with h|⟨rfl,c,_⟩
    · exact shNear (tripleSub a s) h
    exact toNear subset_union_left l.tx c.le l.pc l.px
  have eq : V F ∩ V W = q := by rw [inter_comm,w.meets]
  have small := w.shape.imp And.left id
  have z : W.card = 1 ∨ W.card = 2 := small.imp_right And.left
  have st : Stock G F {W} := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa using z
    · simpa using w.tight
    · simpa using w.sub
    · simpa using w.sep
    · simp [eq,w.pc]
    · simpa using freshAll a w.sub w.tight eq w.pc small
    · simp
    · simp
  have j : Joint G F W q k := ⟨sub,w.sub,ft,w.tight,w.sep,
    (card_union_le _ _).trans (by omega),w.pc,eq⟩
  have massEq : mass {W} = W.card := by simp [mass]
  refine ⟨F,{W},⟨sub,ft,st,by omega,by omega⟩,u,so,size.ge,by omega, ?_, C,cc,?_⟩
  · exact ⟨F,W,q,i,Subset.rfl,w,mem_singleton_self _,fun D m n => (n (mem_singleton.mp m)).elim⟩
  intro x m
  obtain ⟨pc,v,f⟩ := many x m
  have out : ¬ x ⊆ V W := by
    intro g
    have ex := j.only v g pc
    have sz := ksize a (show Kernel G (X ∪ Y) from ⟨B,D,X,Y,p,l,rfl⟩)
    exact noShort f (by omega) (ex.symm ▸ old)
  exact ⟨pc,v,by simpa [whole] using j.preserve a v out f⟩
end BES.Growth
end
