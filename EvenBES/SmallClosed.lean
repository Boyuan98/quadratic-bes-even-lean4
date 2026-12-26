module
public import SmallHost
@[expose] public section
namespace BES.Small
open Finset Block Incidence GlobalCount
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α] {k n t i j : ℕ}
  {G B C D E A S T X Y R W : Fam α} {e f g p q z : Finset α}
  {I J : Finset (Fam α)}

def Rich (G : Fam α) (e : Finset α) :=
  ∃ A ⊆ G, Tight A ∧ e ∈ A ∧ (A.card = 2 ∨ A.card = 3)

def Bright (G : Fam α) (q : Finset α) :=
  ∃ e ∈ G, q ⊆ e ∧ Rich G e

lemma closedBranch (a : Adm k G) (c : Closed G S) (t : Branch B) (b : B ⊆ G)
    (e : (S ∩ B).Nonempty) : B ⊆ S := by
  obtain ⟨p,h⟩ := selfMeet a (inter_subset_right.trans b) e
  exact absorb c t b ⟨p,mem_inter.mpr ⟨shadowMono inter_subset_left h,shadowMono inter_subset_right h⟩⟩

lemma Host.isolated (h : Host G D e) (a : Adm k G) (hk : 4 ≤ k)
    (c : Closed G (bunch D e)) (m : B ∈ diamonds G)
    (i : (bunch D e ∩ B).Nonempty) : B = D := by
  obtain ⟨s,t,r⟩ := dm.mp m
  exact h.only a hk (dm.mpr ⟨closedBranch a c (shortBranch a s t (.inr r)) s i,t,r⟩)

lemma Host.noExtend (h : Host G D e) (a : Adm k G) (hk : 4 ≤ k)
    (c : Closed G (bunch D e)) : ¬ Extends G D := by
  rintro ⟨T,s,t,d,n,o⟩
  obtain ⟨y,z,r⟩ := dm.mp h.mem
  obtain ⟨f,m,w⟩ := exists_mem_notMem_of_card_lt_card (show D.card < T.card by omega)
  have i := s m
  have u := monoV d
  have v := edgeV m
  have l := card_le_card (union_subset u v)
  have j := card_union_add_card_inter (V D) f
  rw [a.1 _ i,z.2] at j
  rw [t.2] at l
  obtain ⟨p,b,pc⟩ := exists_subset_card_eq (show 2 ≤ (V D ∩ f).card by omega)
  have x : p ∈ shadow {f} := sh.mpr ⟨pc,f,mem_singleton_self _,b.trans inter_subset_right⟩
  have g : p ∈ shadow D := by
    by_contra bad
    have e := hole.mpr ⟨b.trans inter_subset_left,pc,bad⟩
    rw [diamondHole a (by omega) h.mem,mem_singleton] at e
    exact o (e ▸ shadowMono (singleton_subset_iff.mpr m) x)
  have q := c f i ⟨p,mem_inter.mpr ⟨shadowMono subset_union_left g,x⟩⟩
  have eq := mem_singleton.mp ((mem_union.mp q).resolve_left w)
  apply o
  exact sh.mpr ⟨(pointInfo a (by omega) h.mem).1.pair,f,m,by rw [eq];exact h.covers⟩

lemma Host.closedEdge (h : Host G D e) (a : Adm k G) (hk : 4 ≤ k)
    (c : Closed G (bunch D e)) : Component G {e} := by
  refine ⟨singleton_subset_iff.mpr h.edge,.one e,fun f m y => ?_⟩
  obtain ⟨p,w⟩ := y
  obtain ⟨u,i⟩ := mem_inter.mp w
  have r := c f m ⟨p,mem_inter.mpr ⟨shadowMono subset_union_right u,i⟩⟩
  rcases mem_union.mp r with z|z
  · exact (disjoint_left.mp (h.shape a hk).2.2
      (shadowMono (singleton_subset_iff.mpr z) i) u).elim
  exact z

lemma Host.rich (h : Host G D e) (a : Adm k G) (hk : 4 ≤ k) : Rich G e :=
  ⟨bunch D e,h.sub,(h.shape a hk).1,mem_union_right _ (mem_singleton_self _),
    .inr (h.size a (by omega))⟩

lemma Host.four (h : Host G D e) (a : Adm k G) (hk : 4 ≤ k)
    (c : ¬ Closed G (bunch D e)) :
    4 < k ∧ ∃ W ⊆ G, Tight W ∧ W.card = 4 ∧ bunch D e ⊆ W ∧
      Disjoint (shadow W) (holes (bunch D e)) := by
  unfold Closed at c
  push Not at c
  obtain ⟨f,m,⟨p,l⟩,o⟩ := c
  have d := disjoint_singleton_right.mpr o
  have s := singleton_subset_iff.mpr m
  have u := h.size a (by omega)
  have i := (h.shape a hk).1
  have sz : (bunch D e).card + ({f} : Fam α).card ≤ k := by rw [u,card_singleton];omega
  obtain ⟨x,y⟩ := mem_inter.mp l
  have pc := (sh.mp x).1
  have pin := (mem_powersetCard.mp (shadowFits _ x)).1
  have fin := (mem_powersetCard.mp (shadowFits _ y)).1
  obtain ⟨t,v,z⟩ := glue a h.sub s i (singleT (a.1 f m)) d sz
    (pc.ge.trans (card_le_card (subset_inter pin fin)))
  rw [u,card_singleton] at v
  refine ⟨v,_,union_subset h.sub s,t,by rw [card_union_of_disjoint d,u,card_singleton],
    subset_union_left,disjoint_left.mpr (fun q j b => ?_)⟩
  obtain ⟨r,w,n⟩ := hole.mp b
  rw [shadowUnion] at j
  have fsub := (mem_powersetCard.mp (shadowFits _ ((mem_union.mp j).resolve_left n))).1
  have e1 := eq_of_subset_of_card_le (subset_inter pin fin) (by omega)
  have e2 := eq_of_subset_of_card_le (subset_inter r fsub) (by omega)
  exact n ((e1.trans e2.symm) ▸ x)

end
end BES.Small
end
