module
public import SixTile
@[expose] public section
namespace BES.Six
open Finset Block Chains Reserve TypeA TypeB Incidence Growth GlobalCount Charge LinkCount
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}
variable {C I L : Finset (Fam α)} {M P U Z H E : Fam α}

def Reward (G K : Fam α) (r : ℕ) :=
  Rich G K ∨ ∃ Z : Fam α, r ≤ Z.card ∧ ∀ p ∈ Z, Record3 G K p ∧ p ∉ shadow G

lemma singleReward (a : Adm k G) (hk : 12 ≤ k) (no : NoSix G)
    (l : Link G B D X Y p) (cx : X.card = 1) {r : ℕ} (r2 : r ≤ 2)
    (act : 2 ≤ r → Active G (X ∪ Y)) : Reward G (X ∪ Y) r := by
  obtain ⟨s,t,_⟩ := kernel a (by omega) l
  obtain ⟨c,z,f⟩ := gapInfo a (by omega) l cx
  have ker : Kernel G (X ∪ Y) := ⟨B,D,X,Y,p,l,rfl⟩
  by_cases enough : r ≤ (gaps (X ∪ Y) \ shadow G).card
  · refine .inr ⟨_,enough,?_⟩
    intro q m
    obtain ⟨v,out⟩ := mem_sdiff.mp m
    obtain ⟨pin,pc⟩ := mem_powersetCard.mp (mem_sdiff.mp v).1
    exact ⟨⟨ker,s,t,c,pc,pin,f q v⟩,out⟩
  left
  have y := card_sdiff_add_card_inter (gaps (X ∪ Y)) (shadow G)
  obtain ⟨q,m⟩ := card_pos.mp (show 0 < (gaps (X ∪ Y) ∩ shadow G).card by omega)
  obtain ⟨v,n⟩ := mem_inter.mp m
  obtain ⟨pin,pc⟩ := mem_powersetCard.mp (mem_sdiff.mp v).1
  obtain ⟨e,h,re⟩ := attachEdge a hk s t (by omega) pin (mem_sdiff.mp v).2 n
  have o := noShort (f q v) (by omega)
  have so : Sole G (X ∪ Y) (X ∪ Y) := by
    intro H u w
    have := ksize a w
    exact eq_of_subset_of_card_le u (by omega)
  have sole := h.sole a o (by simp) so
  have sz : (X ∪ Y ∪ {e}).card = 4 := by rw [card_union_of_disjoint h.dis,c,card_singleton]
  have full := (glue a s h.right t h.t h.dis (by rw [card_singleton];omega)
    (by rw [h.eq,pc])).1
  have sub := union_subset s h.right
  obtain ⟨M,b,u⟩ := h.marks a (f q v) Subset.rfl pin t
  rw [c,card_singleton] at b
  have marks : ∀ w ∈ M, Mark (X ∪ Y ∪ {e}) (X ∪ Y ∪ {e}) (X ∪ Y ∪ {e}) w := by
    intro w hw
    obtain ⟨⟨cw,iw,g⟩,out,_⟩ := u w hw
    refine ⟨cw,iw,?_⟩
    intro U m tu i
    refine union_subset (g U m tu i) (singleton_subset_iff.mpr ?_)
    by_contra bad
    exact out (i.trans (monoV (show U ⊆ X ∪ Y from fun x hx =>
      (mem_union.mp (m hx)).resolve_right (fun z => bad ((mem_singleton.mp z) ▸ hx)))))
  by_cases yes : 2 ≤ r
  · exact activeRich a hk no l (act yes)
      (.inr ⟨e,singleton_subset_iff.mp h.right,q,pc,pin,re,(mem_sdiff.mp v).2,rfl⟩)
      subset_union_left sub full sz sole (by omega : 3 ≤ M.card) marks
  obtain ⟨w,wm,ne⟩ := TypeA.two (M := fun _ : Unit => gaps (X ∪ Y)) (i:=()) z q
  have i := (mem_powersetCard.mp (mem_sdiff.mp wm).1)
  have cov : w ∈ shadow G := by
    by_contra bad
    have pos := card_pos.mpr (show (gaps (X ∪ Y) \ shadow G).Nonempty from
      ⟨w,mem_sdiff.mpr ⟨wm,bad⟩⟩)
    omega
  have out : w ∉ shadow (X ∪ Y ∪ {e}) := by
    rw [shadowUnion]
    intro r
    have yy := (mem_union.mp r).resolve_left (mem_sdiff.mp wm).2
    exact ne (h.only i.1 (nv (shNear (tripleSub a h.right) yy)).1 i.2).symm
  obtain ⟨x,j,_⟩ := attachEdge a hk sub full sz.le (i.1.trans (monoV subset_union_left)) out cov
  apply build a hk no ker subset_union_left sole sz j (.inl (card_singleton x)) (by omega : 3 ≤ M.card)
  exact fun y m => ⟨marks y m,fun eq => (u y m).2.1 (eq.symm ▸ i.1),by simp⟩

def Spare (G : Fam α) (p : Finset α) := p ∉ shadow G ∧ ¬ ∃ J, Record3 G J p

lemma doubleReward (a : Adm k G) (hk : 12 ≤ k) (no : NoSix G)
    (l : Link G B D X Y p) (cx : X.card = 2) :
    Rich G (X ∪ Y) ∨ (¬ Active G (X ∪ Y) ∧ Spare G p) := by
  obtain ⟨s,t,_⟩ := kernel a (by omega) l
  obtain ⟨c,so,M,b,m⟩ := startDouble a (by omega) l cx
  have ker : Kernel G (X ∪ Y) := ⟨B,D,X,Y,p,l,rfl⟩
  by_cases act : Active G (X ∪ Y)
  · exact .inl (activeRich a hk no l act (.inl rfl) Subset.rfl s t c so (by omega : 3 ≤ M.card) m)
  by_cases cov : ∃ q ∈ M, q ∈ shadow G
  · obtain ⟨q,v,h⟩ := cov
    have z := m q v
    have out : q ∉ shadow (X ∪ Y) := fun g => noShort z.2.2 (by omega) (shNear (tripleSub a s) g)
    obtain ⟨e,j,_⟩ := attachEdge a hk s t c.le z.2.1 out h
    left
    apply build a hk no ker Subset.rfl so c j (.inl (card_singleton e))
      (show 3 ≤ (M.erase q).card by rw [card_erase_of_mem v];omega)
    exact fun x u => ⟨m _ (mem_erase.mp u).2,(mem_erase.mp u).1,by simp⟩
  by_cases ex : ∃ J, Record3 G J p
  · obtain ⟨J,r⟩ := ex
    have pc := r.size
    have pin := l.px.trans (monoV (show X ⊆ X ∪ Y from subset_union_left))
    have sep := exclude a r.sub s r.tight t r.pin pin r.force
      (fun z => by have h := congrArg Finset.card (so J z r.ker);omega) (by omega)
    have j := joint a t r.tight s r.sub sep.symm (by omega) l.pc pin r.pin
    left
    apply build a hk no ker Subset.rfl so c j (.inr pc) (by omega : 3 ≤ M.card)
    intro q v
    have o := noShort (m q v).2.2 (by omega)
    exact ⟨m q v,fun eq => o (eq.symm ▸ toNear subset_union_left l.tx cx.le l.pc l.px),
      fun _ h => cov ⟨q,v,h⟩⟩
  exact .inr ⟨act,(l.kind.resolve_left (by omega)).2,ex⟩

end BES.Six
end
