module
public import InitialB
@[expose] public section
namespace BES.Growth
open Finset Block Chains Reserve TypeA TypeB Incidence
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}

lemma Base.keep (a : Adm k G) (ev : Even k) (b : Base G F R k)
    (o : OptionAt G W p) (hp : Mark F (whole F R) K p) (sz : 3 ≤ K.card) :
    Base G F (insert W R) k ∧ mass (insert W R) = mass R + W.card ∧
    ∀ q, q ≠ p → Mark F (whole F R) K q → Mark F (whole F (insert W R)) K q := by
  obtain ⟨h,l⟩ := b.add a ev o hp.2.1 (noShort hp.2.2 sz)
  obtain ⟨r,e,u⟩ := ins b.stock o h hp.2.1 a
  refine ⟨⟨b.sub,b.tight,r,by omega,?_⟩,e,?_⟩
  · intro g
    exact b.parity (fun ⟨Z,m,z⟩ => g ⟨Z,mem_insert_of_mem m,z⟩)
  intro q n m
  rw [u]
  have v := m.2.1.trans (monoV (show F ⊆ whole F R from subset_union_left))
  exact ⟨m.1,m.2.1,h.preserve a v (fun y => n (h.only v y m.1)) m.2.2⟩

lemma enlarge (a : Adm k G) (ev : Even k) (s : State G K F R k) (sz : 3 ≤ K.card)
    {x y z : Finset α} {U V' T : Fam α}
    (i : Mark F (whole F R) K x) (j : Mark F (whole F R) K y) (l : Mark F (whole F R) K z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (o : OptionAt G U x) (v : OptionAt G V' y) (w : OptionAt G T z)
    (same : U.card = V'.card) :
    ∃ F' R', State G K F' R' k ∧ F.card < F'.card := by
  obtain ⟨b,e,m⟩ := s.toBase.keep a ev v j sz
  obtain ⟨d,g,n⟩ := b.keep a ev w (m z yz.symm l) sz
  have new := n x xz (m x xy i)
  obtain ⟨h,lim⟩ := d.add a ev o i.2.1 (noShort new.2.2 sz)
  have sub : F ⊆ whole F (insert T (insert V' R)) := subset_union_left
  have dis := Disjoint.mono_left sub h.dis
  have cnt := card_union_of_disjoint dis
  have u1 := card_pos.mpr o.tight.1
  have u2 : U.card ≤ 2 := by rcases o.size with x|⟨x,_⟩ <;> omega
  have z1 := card_pos.mpr w.tight.1
  have base := s.cap
  have lo := s.lo
  have jf := joint a s.tight o.tight s.sub o.sub dis (by omega) o.pc i.2.1 o.pin
  have ft := (glue a s.sub o.sub s.tight o.tight dis (by omega)
    (by have := card_le_card (subset_inter i.2.1 o.pin);rw [o.pc] at this;omega)).1
  have no := noShort new.2.2 sz
  have so := jf.sole a (fun r => no (nearMono sub r)) u2 s.sole
  refine ⟨F ∪ U,insert T (insert V' R),⟨⟨union_subset s.sub o.sub,ft,transfer d.stock h i.2.1,
    by omega,?_⟩,s.core.trans subset_union_left,so,by omega,by omega,?_,?_⟩,by omega⟩
  · intro bad
    have y2 : V'.card ≠ 1 := fun c => bad ⟨V',by simp,c⟩
    have := d.parity bad
    omega
  · obtain ⟨F₀,W,q,init,old,att,hm,rest⟩ := s.origin
    refine ⟨F₀,W,q,init,old.trans subset_union_left,att,mem_insert_of_mem (mem_insert_of_mem hm),?_⟩
    intro D hd diff
    have inc : V F ⊆ V (F ∪ U) := monoV subset_union_left
    rcases mem_insert.mp hd with rfl|ht
    · exact ⟨z,l.2.1.trans inc,w⟩
    rcases mem_insert.mp ht with rfl|hr
    · exact ⟨y,j.2.1.trans inc,v⟩
    obtain ⟨p,m,r⟩ := rest D hr diff
    exact ⟨p,m.trans inc,r⟩
  obtain ⟨C,c,f⟩ := h.marks a new.2.2 sub i.2.1 s.tight
  have size : 4 ≤ C.card := by
    rw [c]
    exact (show 4 ≤ F.card * 1 by simpa using lo).trans (Nat.mul_le_mul_left _ u1)
  have eq : whole (F ∪ U) (insert T (insert V' R)) = whole F (insert T (insert V' R)) ∪ U := by
    unfold whole
    ac_rfl
  rw [eq]
  exact ⟨C,size,fun p hp => (f p hp).1⟩

theorem finish (a : Adm k G) (ev : Even k) (active : Active G K)
    (s : State G K F R k) :
    ∃ F R p q, State G K F R k ∧ p ≠ q ∧ Mark F (whole F R) K p ∧
      Mark F (whole F R) K q ∧ p ∉ near G ∧ q ∉ near G := by
  obtain ⟨Z,_,⟨L,b⟩,mx⟩ := largest (fun Z => ∃ L, State G K Z L k) ⟨F,s.sub,R,s⟩
  obtain ⟨C,c,m⟩ := b.many
  by_cases enough : 1 < (C \ near G).card
  · obtain ⟨p,i,q,j,n⟩ := one_lt_card.mp enough
    exact ⟨Z,L,p,q,b,n,m _ (mem_sdiff.mp i).1,m _ (mem_sdiff.mp j).1,
      (mem_sdiff.mp i).2,(mem_sdiff.mp j).2⟩
  have h := card_sdiff_add_card_inter C (near G)
  obtain ⟨A,d,y⟩ := exists_subset_card_eq (show 3 ≤ (C ∩ near G).card by omega)
  obtain ⟨p,q,r,pq,pr,qr,rfl⟩ := card_eq_three.mp y
  have get : ∀ x ∈ ({p,q,r} : Fam α), Mark Z (whole Z L) K x ∧ ∃ W, OptionAt G W x := by
    intro x u
    obtain ⟨i,j⟩ := mem_inter.mp (d u)
    exact ⟨m x i,select a j⟩
  obtain ⟨i,U,o⟩ := get p (by simp)
  obtain ⟨j,W,v⟩ := get q (by simp)
  obtain ⟨l,T,w⟩ := get r (by simp)
  have sz : 3 ≤ K.card := by have := ksize a (activeKernel active); omega
  have more : ∃ F' R', State G K F' R' k ∧ Z.card < F'.card := by
    by_cases eq : U.card = W.card
    · exact enlarge a ev b sz i j l pq pr qr o v w eq
    by_cases eq' : U.card = T.card
    · exact enlarge a ev b sz i l j pr pq qr.symm o w v eq'
    have x := o.size.imp_right And.left
    have y := v.size.imp_right And.left
    have z := w.size.imp_right And.left
    exact enlarge a ev b sz j l i qr pq.symm pr.symm v w o (by omega)
  obtain ⟨A',R',n,big⟩ := more
  exact (big.not_ge (mx A' n.sub ⟨R',n⟩)).elim
end BES.Growth
end
