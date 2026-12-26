module
public import TemplateClosure
public import Theorem61
@[expose] public section
/-! The equality case in the four-edge estimate without tight six-sets. -/
namespace BES.Templates
open Finset Block Chains Reserve TypeA TypeB Incidence Growth GlobalCount Charge LinkCount External Six
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {p q : Finset α}
  {C I L : Finset (Fam α)} {M Z : Fam α}

/-- At most one pair in a tight four-set can have a short witness
    outside it but none inside it. -/
lemma atMostOne (a : Adm k G) (hk : 12 ≤ k) (no : NoSix G)
    (s : F ⊆ G) (t : Tight F) (c : F.card = 4) :
    (((V F).powersetCard 2 ∩ near G) \ near F).card < 2 := by
  have o := blocked (d:=2) a s t (by omega) (by rw [c];exact no)
  apply lt_of_le_of_lt _ (hitBound o (show 1 < 2 by decide) (mul_one 2))
  apply card_le_card
  intro p m
  obtain ⟨i,n⟩ := mem_sdiff.mp m
  obtain ⟨v,h⟩ := mem_inter.mp i
  obtain ⟨pin,pc⟩ := mem_powersetCard.mp v
  rw [← short] at h
  obtain ⟨j,b,_,T,u,w,e,d⟩ := memPairs.mp h
  have dis : Disjoint F T := by
    by_contra nd
    obtain ⟨ft,_,eq,_⟩ := uncross a s u t w (not_disjoint_iff_nonempty_inter.mp nd)
      ((card_union_le _ _).trans (by omega))
    exact n (toNear inter_subset_left ft (card_le_card inter_subset_right |>.trans (by omega))
      pc (by rw [eq]; exact subset_inter pin d))
  have y : T.card ≠ 2 := by
    intro bad
    have z := card_le_card (subset_inter pin d)
    rw [pc] at z
    exact no _ (union_subset s u) (glue a s u t w dis (by omega) z).1
      (by rw [card_union_of_disjoint dis,c,bad])
  have := card_pos.mpr w.1
  exact mem_filter.mpr ⟨v,pc,T,subset_sdiff.mpr ⟨u,dis.symm⟩,w,by omega,d⟩

lemma fewMarks (a : Adm k G) (hk : 12 ≤ k) (no : NoSix G)
    (all : pairs G 4 ⊆ near G) (s : F ⊆ G) (t : Tight F) (c : F.card = 4)
    (l : 3 ≤ K.card) (h : ∀ p ∈ M, Mark F F K p) : M.card < 2 := by
  apply lt_of_le_of_lt _ (atMostOne a hk no s t c)
  apply card_le_card
  intro p m
  obtain ⟨pc,pin,f⟩ := h p m
  exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_powersetCard.mpr ⟨pin,pc⟩,
    all (memPairs.mpr ⟨4,le_rfl,pc,F,s,t,c,pin⟩)⟩,noShort f l⟩

lemma allLinks (a : Adm k G) (hk : 12 ≤ k) (no : NoSix G)
    (all : pairs G 4 ⊆ near G) (ker : Kernel G K) :
    (gaps K).card = 2 ∧ ∀ p ∈ gaps K, Record3 G K p ∧ p ∉ shadow G := by
  obtain ⟨B,D,X,Y,p,l,rfl⟩ := ker
  obtain ⟨s,t,_⟩ := kernel a (by omega) l
  rcases l.kind with c|⟨c,_⟩
  · obtain ⟨sz,z,f⟩ := gapInfo a (by omega) l c
    refine ⟨z,?_⟩
    intro q m
    obtain ⟨pin,pc⟩ := mem_powersetCard.mp (mem_sdiff.mp m).1
    refine ⟨⟨⟨_,_,_,_,_,l,rfl⟩,s,t,sz,pc,pin,f q m⟩,?_⟩
    intro n
    obtain ⟨e,j,_⟩ := attachEdge a hk s t (by omega) pin (mem_sdiff.mp m).2 n
    have size : (X ∪ Y ∪ {e}).card = 4 := by rw [card_union_of_disjoint j.dis,sz,card_singleton]
    have full := (glue a s j.right t j.t j.dis (by rw [card_singleton];omega)
      (by rw [j.eq,pc])).1
    obtain ⟨M,b,u⟩ := j.marks a (f q m) Subset.rfl pin t
    rw [sz,card_singleton] at b
    have := fewMarks (K:=X ∪ Y) (M:=M) a hk no all (union_subset s j.right) full size
      (by omega) (fun w v => (u w v).1)
    omega
  obtain ⟨n,_,M,w,h⟩ := startDouble a (by omega) l c
  have := fewMarks a hk no all s t n (by omega) h
  omega

end
end BES.Templates
end
