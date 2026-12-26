module
public import Joint
@[expose] public section
namespace BES.Growth
open Finset Block Chains Reserve TypeA TypeB Incidence
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}

abbrev whole (F : Fam α) (R : Finset (Fam α)) := F ∪ R.biUnion id
structure Base (G F : Fam α) (R : Finset (Fam α)) (k : ℕ) : Prop where
  sub : F ⊆ G
  tight : Tight F
  stock : Stock G F R
  lim : F.card + mass R < k
  parity : ¬ single R → F.card % 2 = 0

structure OptionAt (G W : Fam α) (p : Finset α) : Prop where
  sub : W ⊆ G
  tight : Tight W
  size : W.card = 1 ∨ (W.card = 2 ∧ p ∉ shadow G)
  pc : p.card = 2
  pin : p ⊆ V W

lemma select (a : Adm k G) (m : p ∈ near G) : ∃ W, OptionAt G W p := by
  by_cases c : p ∈ shadow G
  · obtain ⟨pc,e,h,u⟩ := sh.mp c
    exact ⟨{e},singleton_subset_iff.mpr h,singleT (a.1 _ h),.inl (card_singleton _),
      pc,by rwa [singleV]⟩
  rcases nr.mp m with ⟨pc,W,h,t,v,g⟩|⟨pc,W,h,t,v,g⟩
  · obtain ⟨e,rfl⟩ := card_eq_one.mp v
    rw [singleV] at g
    exact (c (sh.mpr ⟨pc,e,singleton_subset_iff.mp h,g⟩)).elim
  exact ⟨W,h,t,.inr ⟨v,c⟩,pc,g⟩

lemma Base.add (a : Adm k G) (ev : Even k) (b : Base G F R k)
    (o : OptionAt G W p) (v : p ⊆ V F) (out : p ∉ near (whole F R)) :
    Joint G (whole F R) W p k ∧ F.card + mass R + W.card < k := by
  obtain ⟨t,s⟩ := stockTight a b.tight b.sub b.stock b.lim.le
  have m := v.trans (monoV (show F ⊆ whole F R from subset_union_left))
  have c := weight b.stock
  have l := b.lim
  have w : W.card ≤ 2 := by rcases o.size with e|⟨e,_⟩ <;> omega
  have dis : Disjoint (whole F R) W := by
    by_contra bad
    have hit := not_disjoint_iff_nonempty_inter.mp bad
    have pos := card_pos.mpr hit
    have g := card_union_add_card_inter (whole F R) W
    unfold whole at *
    obtain ⟨u,_,e,_⟩ := uncross a s o.sub t o.tight hit (by omega)
    have i := (card_le_card (show (F ∪ R.biUnion id) ∩ W ⊆ W from inter_subset_right)).trans w
    exact out (toNear inter_subset_left u i o.pc (by rw [e];exact subset_inter m o.pin))
  have bound : F.card + mass R + W.card ≤ k := by
    by_contra! bad
    obtain ⟨z,hz⟩ := ev
    have one : single R := by
      by_contra h
      have := b.parity h
      have := evenMass b.stock h
      omega
    obtain ⟨L,sub,e⟩ := spectrum b.stock (k-F.card-W.card) (by omega) (.inr one)
    have pos : 0 < mass R := by
      obtain ⟨Z,r,y⟩ := one
      have g : mass (R.erase Z) + Z.card = mass R := sum_erase_add _ (fun U : Fam α => U.card) r
      omega
    have r := restrict b.stock sub
    obtain ⟨u,h⟩ := stockTight a b.tight b.sub r (by omega)
    have sz := weight r
    have d := Disjoint.mono_left (union_subset_union (Subset.refl F)
      (biUnion_subset_biUnion_of_subset_left id sub)) dis
    have g := card_le_card (subset_inter (v.trans (monoV (show F ⊆ whole F L from subset_union_left))) o.pin)
    have pc := o.pc
    unfold whole at g
    have no := (glue a h o.sub u o.tight d (by omega) (by omega)).2.1
    omega
  have h := joint a t o.tight s o.sub dis (by omega) o.pc m o.pin
  have g := card_le_card (subset_inter m o.pin)
  have pc := o.pc
  unfold whole at g
  exact ⟨h,by have := (glue a s o.sub t o.tight dis (by omega) (by omega)).2.1;omega⟩

lemma ins (r : Stock G F R) (o : OptionAt G W p)
    (h : Joint G (whole F R) W p k) (pin : p ⊆ V F) (a : Adm k G) :
    Stock G F (insert W R) ∧ mass (insert W R) = mass R + W.card ∧
      whole F (insert W R) = whole F R ∪ W := by
  have sub : F ⊆ whole F R := subset_union_left
  have sub' : ∀ Z ∈ R, Z ⊆ whole F R := fun Z m =>
    (show Z ⊆ R.biUnion id from subset_biUnion_of_mem id m).trans subset_union_right
  have d : ∀ Z ∈ R, Disjoint W Z := fun Z m => Disjoint.mono_right (sub' Z m) h.dis.symm
  have n : W ∉ R := by
    intro m
    obtain ⟨e,v⟩ := o.tight.1
    exact disjoint_left.mp (d W m) v v
  have fresh : ∀ Z ∈ R, Disjoint (V W \ V F) (V Z \ V F) := by
    intro Z m
    apply disjoint_left.mpr
    intro x i j
    obtain ⟨u,v⟩ := mem_sdiff.mp i
    have e := mem_inter.mpr ⟨monoV (sub' Z m) (mem_sdiff.mp j).1,u⟩
    rw [h.eq] at e
    exact v (pin e)
  have eq : V F ∩ V W = p := Subset.antisymm
    ((inter_subset_inter (monoV sub) Subset.rfl).trans h.eq.subset) (subset_inter pin o.pin)
  have small : W.card = 1 ∨ W.card = 2 ∧ p ∉ shadow W := by
    rcases o.size with c|⟨c,m⟩
    · exact .inl c
    · exact .inr ⟨c,fun u => m (shadowMono o.sub u)⟩
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,by simp [mass,n,add_comm],?_⟩
  · rw [forall_mem_insert]; exact ⟨small.imp_right And.left,r.small⟩
  · rw [forall_mem_insert]; exact ⟨o.tight,r.tight⟩
  · rw [forall_mem_insert]; exact ⟨o.sub,r.sub⟩
  · rw [forall_mem_insert]; exact ⟨Disjoint.mono_left sub h.dis,r.dis⟩
  · rw [forall_mem_insert]; exact ⟨by rw [eq,o.pc],r.attach⟩
  · rw [forall_mem_insert]; exact ⟨freshAll a o.sub o.tight eq o.pc small,r.fullNew⟩
  · intro U m Z z ne
    rcases mem_insert.mp m with rfl|mm <;> rcases mem_insert.mp z with rfl|z
    · contradiction
    · exact fresh _ z
    · exact (fresh _ mm).symm
    · exact r.fresh _ mm _ z ne
  · intro U m Z z ne
    rcases mem_insert.mp m with rfl|mm <;> rcases mem_insert.mp z with rfl|z
    · contradiction
    · exact d _ z
    · exact (d _ mm).symm
    · exact r.distinct mm z ne
  · simp [whole,union_left_comm,union_comm]

lemma transfer (r : Stock G F R) (h : Joint G (whole F R) W p k) (pin : p ⊆ V F) :
    Stock G (F ∪ W) R := by
  have sub : ∀ Z ∈ R, Z ⊆ whole F R := fun Z m =>
    (show Z ⊆ R.biUnion id from subset_biUnion_of_mem id m).trans subset_union_right
  have eq : ∀ Z ∈ R, V (F ∪ W) ∩ V Z = V F ∩ V Z := by
    intro Z m
    refine Subset.antisymm ?_ (inter_subset_inter (monoV subset_union_left) Subset.rfl)
    intro x i
    obtain ⟨u,v⟩ := mem_inter.mp i
    refine mem_inter.mpr ⟨?_,v⟩
    rw [show V (F ∪ W) = V F ∪ V W by unfold V;rw [union_biUnion]] at u
    rcases mem_union.mp u with w|w
    · exact w
    have e := mem_inter.mpr ⟨monoV (sub Z m) v,w⟩
    rw [h.eq] at e
    exact pin e
  refine ⟨r.small,r.tight,r.sub,fun Z m => disjoint_union_left.mpr
    ⟨r.dis Z m,Disjoint.mono_right (sub Z m) h.dis.symm⟩,fun Z m => by rw [eq Z m,r.attach Z m],
    ?_,?_,r.distinct⟩
  have l : ∀ Z : Fam α, V Z \ V (F ∪ W) ⊆ V Z \ V F :=
    fun Z => sdiff_subset_sdiff Subset.rfl (monoV subset_union_left)
  exact fun Z m e y => (l Z).trans (r.fullNew Z m e y)
  intro Z m U u ne
  exact Disjoint.mono (sdiff_subset_sdiff Subset.rfl (monoV subset_union_left))
    (sdiff_subset_sdiff Subset.rfl (monoV subset_union_left)) (r.fresh Z m U u ne)
end BES.Growth
end
