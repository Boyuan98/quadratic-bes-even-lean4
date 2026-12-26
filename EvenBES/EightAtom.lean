module
public import EightA
@[expose] public section
namespace BES.Eight
open Seven Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k : ℕ}

variable {I C E : Finset (Fam α)}

def Atom (L : Fam α) (E : Finset (Fam α)) (p : Finset α) :=
  Witness L p 1 ∨ ∃ B ∈ E, Witness B p 1
def Quiet (A L : Fam α) (E : Finset (Fam α)) := ∀ p ∈ allP A, Atom L E p → False
lemma atomSingle (f : Frame G M L C E) (s : single L E p) : Atom L E p :=
  .inl ((shOne f.clean.a).mp s.2)
lemma contactA (f : Frame G M L C E) (x : A ∈ C) :
    Contacts G A ((allP A).filter (hitB C E)) 6 := by
  intro p m
  obtain ⟨u,⟨B,h,y⟩,_⟩ := mem_filter.mp m
  exact ⟨u,B,f.six.block _ h,f.ab x h,y⟩
lemma alt {β : Type} [DecidableEq β] {P : Finset β} (l : 2 ≤ P.card) (p : β) :
    ∃ q ∈ P, p ≠ q := by
  obtain ⟨q,m,n⟩ := exists_mem_notMem_of_card_lt_card (show ({p} : Finset β).card < P.card by rw [card_singleton];exact l)
  exact ⟨q,m,Ne.symm (mt mem_singleton.mpr n)⟩
lemma atomFull (f : Frame G M L C E) (x : A ∈ C)
    (l : 2 ≤ cnt (allP A) (hitB C E)) (u : p ∈ allP A) (v : full C E p) : Atom L E p := by
  obtain ⟨q,m,n⟩ := alt l p
  obtain ⟨w,D,d,g,z⟩ := contactA f x q m
  obtain ⟨_,B,h,y⟩ := v
  obtain ⟨W,t,s,_,r⟩ := shortAt f.a (f.aa x) d g rfl w z (f.six.block _ h).sub (f.ab x h) u y (.inl n.symm)
  exact .inr ⟨B,h,Box.wit (show Box B W 1 from ⟨s,t.t,t.c⟩) r⟩

lemma atomBox (f : Frame G M L C E) (x : A ∈ C) (u : p ∈ allP A) (v : Atom L E p) :
    ∃ W, Box G W 1 ∧ p ∈ allP W ∧ Disjoint A W ∧ (∀ D ∈ C, Disjoint D W) ∧
      ∀ S i, Box L S i → i ≤ 7 → ∀ q ∈ allP A, q ∈ allP S → p ≠ q ∨ p ∉ shadow L → Disjoint S W := by
  rcases v with h|⟨B,y,h⟩
  · obtain ⟨W,t,m⟩ := getBox h
    refine ⟨W,liftBox t f.ll,m,f.al x t.sub,fun _ z => f.al z t.sub,?_⟩
    intro S i s l q w z n
    have k := n.resolve_right (not_not.mpr ((shOne f.clean.a).mpr h))
    exact apartOn f.a (f.aa x) (liftBox s f.ll) (liftBox t f.ll) (f.al x s.sub) (f.al x t.sub)
      (by omega) k.symm w z u m
  obtain ⟨W,t,m⟩ := getBox h
  exact ⟨W,liftBox t (f.six.block _ y).sub,m,Disjoint.mono_right t.sub (f.ab x y),
    fun _ z => Disjoint.mono_right t.sub (f.ab z y),
    fun _ _ s _ _ _ _ _ => Disjoint.mono_right t.sub (f.bl y s.sub).symm⟩
lemma quietLong (f : Frame G M L C E) (x : A ∈ C) (w : q ∈ allP A)
    (z : Long L q) : Quiet A L E := by
  intro p u v
  obtain ⟨W,t,i,d,_,r⟩ := atomBox f x u v
  obtain ⟨S,s,g,J,j,h,_⟩ := z
  have y := allMono h (lock g)
  have dis := r J 7 j le_rfl q w y (by
    by_cases n : p = q
    · subst p;exact .inr (freeShadow f.clean s g (.inr rfl))
    exact .inl n)
  exact Box.forbid f.a (Box.add f.a (f.aa x) (liftBox j f.ll) (f.al x j.sub) (by decide) w y).1 t
    (disjoint_union_left.mpr ⟨d,dis⟩) rfl (allMono subset_union_left u) i

lemma quietMate (f : Frame G M L C E) (x : A ∈ C) (w : q ∈ allP A) (z : active L E q)
    (m : 0 < cnt (allP A) (mate C A)) : Quiet A L E := by
  intro p u v
  obtain ⟨W,t,i,d,k,r⟩ := atomBox f x u v
  obtain ⟨b,y,D,e,n,j⟩ := cntPos m
  obtain ⟨_,s,g⟩ := z
  have dis := r _ _ s (by decide) q w (lock g) (by
    by_cases ne : p = q
    · subst p;exact .inr (freeShadow f.clean s g (.inl rfl))
    exact .inl ne)
  have l := (Box.add f.a (f.aa x) (f.aa e) (f.four.pw x e n) (by decide) y j).1
  have a := (Box.add f.a l (liftBox s f.ll) (disjoint_union_left.mpr ⟨f.al x s.sub,f.al e s.sub⟩)
    (by decide) (allMono subset_union_left w) (lock g)).1
  exact Box.forbid f.a a t (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨d,k _ e⟩,dis⟩)
    rfl (allMono (subset_union_left.trans subset_union_left) u) i

lemma smallSY (f : Frame G M L C E) (x : A ∈ C) (l : 2 ≤ cnt (allP A) (hitB C E))
    (s : 0 < cnt (allP A) (single L E)) : cnt (allP A) (full C E) = 0 := by
  obtain ⟨p,u,v⟩ := cntPos s
  by_contra! bad
  obtain ⟨q,w,z⟩ := cntPos (Nat.pos_of_ne_zero bad)
  obtain ⟨r,m,n⟩ := alt l q
  obtain ⟨a,B,b,d,y⟩ := contactA f x r m
  have e : p ≠ r := fun h => v.1 (h.symm ▸ (mem_filter.mp m).2.1)
  have ne : p ≠ q := fun h => v.1 (h.symm ▸ z.1.1)
  obtain ⟨S,i,_,g,j⟩ := shortAt f.a (f.aa x) b d rfl a y f.rem (f.rA x) u (remoteSingle f v) (.inl e.symm)
  obtain ⟨T,t,_,k,h⟩ := shortAt f.a (f.aa x) b d rfl a y f.rem (f.rA x) w (remoteFull f z) (.inl n.symm)
  exact banTen f.a (Box.add f.a (f.aa x) b d (by decide) a y).1 i t g k ne
    (allMono subset_union_left u) j (allMono subset_union_left w) h

end
end BES.Eight
end
