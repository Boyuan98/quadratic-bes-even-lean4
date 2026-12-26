module
public import TreeLoss
@[expose] public section
namespace BES.Tree
open Finset
open scoped Classical
noncomputable section
variable {I J K B S T H : Shape} {p q r : Node} {i j l n m : ℕ}

lemma meetPt (x : ℕ) (h : x ∈ pts I) (t : x ∈ pts J) : x ∈ pts (I ∩ J) := by
  rcases mem_union.mp h with w|w
  · exact mem_union_left _ w
  obtain ⟨p,m,u⟩ := mem_biUnion.mp w
  obtain ⟨q,n,v⟩ := mem_biUnion.mp ((mem_union.mp t).resolve_left (disjoint_left.mp (bornBase p) u))
  have e : p = q := by by_contra d; exact disjoint_left.mp (bornDis d) u v
  subst q
  exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_inter.mpr ⟨m,n⟩,u⟩)

lemma closed (g : Good I) (s : J ⊆ I) (v : V J ⊆ pts J) : Good J := by
  induction g generalizing J with
  | nil => rw [Subset.antisymm s (empty_subset _)];exact .nil
  | @step K p a h ih =>
    by_cases n : p ∈ J
    · have b : J.erase p ⊆ K := fun _ m =>
        (mem_insert.mp (s (mem_erase.mp m).2)).resolve_left (mem_erase.mp m).1
      have d := kidsDis (legalInfo h).2.2
      have t : ∀ x ∈ V J, x ∈ pts K → x ∈ pts (J.erase p) := by
        intro x y z
        have k := v y
        rw [← insert_erase n,ptIns] at k
        exact (mem_union.mp k).resolve_right (fun r => disjoint_left.mp d r z)
      have w : V (J.erase p) ⊆ pts (J.erase p) :=
        fun _ y => t _ (monoV (erase_subset _ _) y) (a.v (monoV b y))
      have u : p ⊆ pts (J.erase p) := fun _ m => t _ (mem_biUnion.mpr ⟨p,n,m⟩) ((legalInfo h).1 m)
      simpa only [insert_erase n] using (ih b w).step (down h b u)
    exact ih (fun _ m => (mem_insert.mp (s m)).resolve_left (by rintro rfl;contradiction)) v

lemma Good.inter (g : Good I) (h : Good J) : Good (I ∩ J) :=
  closed g inter_subset_left (fun x m => meetPt x (g.v (monoV inter_subset_left m)) (h.v (monoV inter_subset_right m)))

lemma up (h : p ∈ legal I) (s : I ⊆ J) (n : p ∉ J) (g : Good J) : p ∈ legal J := by
  by_cases e : I = ∅
  · simp [legal,e] at h
    subst p
    by_cases y : J = ∅
    · simp [legal,y]
    exact (n (g.root y)).elim
  have u := (legalInfo h).1
  have c := (legalInfo h).2.1
  rw [legal,ite_eq_right e] at h
  rw [legal,ite_eq_right (fun z => e (Subset.antisymm (s.trans z.subset) (empty_subset _)))]
  refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨u.trans (ptMono s),c⟩,?_⟩
  intro y
  have b := (mem_sdiff.mp h).2
  obtain ⟨q,w,z⟩ := mem_biUnion.mp ((mem_union.mp y).resolve_left
    (fun r => b (mem_union_left _ r)))
  have o : q ∉ I := fun v => b (mem_union_right _ (mem_biUnion.mpr ⟨q,v,z⟩))
  have t : p ⊆ q := fun _ m => (mem_union.mp ((mem_powersetCard.mp z).1 m)).resolve_right
    (fun r => disjoint_left.mp (kidsDis o) r (u m))
  exact n ((eq_of_subset_of_card_le t (by rw [c,(g.info w).2.1])).symm ▸ w)

lemma Good.union (g : Good I) (h : Good J) : Good (I ∪ J) := by
  induction g with
  | nil => simpa
  | @step K p a v ih =>
    rw [insert_union]
    by_cases n : p ∈ K ∪ J
    · rwa [insert_eq_of_mem n]
    exact ih.step (up v subset_union_left n ih)
lemma big {β : Type} {P : Finset β} {f : β → Shape}
    (h : ∀ i ∈ P, Good (f i)) : Good (P.biUnion f) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [Good.nil]
  | insert i P _ ih =>
    rw [biUnion_insert]
    exact (h _ (mem_insert_self _ _)).union (ih fun j m => h j (mem_insert_of_mem m))

def key (I : Shape) := if h : (leaves I).Nonempty then h.choose else seed
def prev (I : Shape) := I.erase (key I)
lemma main.last (h : main I) : key I ∈ leaves I := by
  have v : (leaves I).Nonempty := card_pos.mp (by rw [h.2];decide)
  rw [key,dite_eq_left v];exact v.choose_spec
lemma main.mem (h : main I) : key I ∈ I := (mem_filter.mp h.last).1
lemma main.before (h : main I) : Good (prev I) ∧ key I ∈ legal (prev I) := eraseLeaf h.1 h.last
lemma main.back (h : main I) : insert (key I) (prev I) = I := insert_erase h.mem
lemma main.sz (h : main I) : (prev I).card + 1 = I.card := card_erase_add_one h.mem
lemma main.minimal (h : main I) (g : Good J) (v : key I ∈ J) : I ⊆ J := by
  by_contra n
  have s : I ∩ J ⊂ I := ⟨inter_subset_left,fun y => n (y.trans inter_subset_right)⟩
  obtain ⟨p,w,o⟩ := extraLeaf h.1 (h.1.inter g) s
  have e := card_le_one.mp h.2.le p w _ h.last
  subst p;exact o (mem_inter.mpr ⟨h.mem,v⟩)
lemma main.uniq (h : main I) (g : main J) (e : key I = key J) : I = J :=
  Subset.antisymm (h.minimal g.1 (e.symm ▸ g.mem)) (g.minimal h.1 (e ▸ h.mem))

lemma principal (g : Good I) (m : p ∈ I) : ∃ J ⊆ I, main J ∧ key J = p := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases h : ∃ q ∈ leaves I, q ≠ p
    · obtain ⟨q,w,e⟩ := h
      obtain ⟨J,s,t,u⟩ := ih _ (erase_ssubset (mem_filter.mp w).1) (eraseLeaf g w).1
        (mem_erase.mpr ⟨e.symm,m⟩)
      exact ⟨_,s.trans (erase_subset _ _),t,u⟩
    obtain ⟨q,w,_⟩ := extraLeaf g Good.nil ⟨empty_subset _,fun v => notMem_empty _ (v m)⟩
    have z : leaves I = {p} := by
      ext r;rw [mem_singleton]
      exact ⟨fun y => by by_contra n;exact h ⟨r,y,n⟩,by
        rintro rfl; have e : q = r := by by_contra n;exact h ⟨q,w,n⟩
        rwa [← e]⟩
    have t : main I := ⟨g,by rw [z,card_singleton]⟩
    exact ⟨I,Subset.rfl,t,mem_singleton.mp (z ▸ t.last : key I ∈ ({p} : Shape))⟩

end
end BES.Tree
end
