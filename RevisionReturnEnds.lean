module
public import RevisionReturn
@[expose] public section
/-!
The simultaneous 4+3+3+2 and 4+4+3+1 exclusions at a paired
four-edge block. This works for any of the short charges made in
the two rows. In particular an edge may witness a pair in two
different four-edge blocks, but cannot pay at both ends of a link.
-/
namespace BES.Revision.Return
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine Ten
open BES.Revision.Blocks
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y H M P L : Fam α}
  {p q r : Finset α} {i j n m b : ℕ} {C E : Finset (Fam α)}
  {l v : Finset α → Prop} {w : Finset α → ℕ}

lemma otherEnd (f : Frame G M L C E) (x : A ∈ C) (u : p ∈ allP A)
    (z : active L E p) (n : p ≠ q) (k : q ∈ locks (mark L p)) (y : D ∈ C)
    (h : q ∈ allP D) : A ≠ D ∧ ∀ r ∈ allP A, r ∉ allP D := by
  obtain ⟨_,s,g⟩ := z
  have ne : A ≠ D := by
    rintro rfl
    exact n (Box.only f.a (f.aa x) (liftBox s f.ll) (f.al x s.sub) (by decide)
      u (lock g) h (lock k))
  refine ⟨ne,fun _ i j => ?_⟩
  have b := (Box.add f.a (f.aa x) (f.aa y) (f.four.pw x y ne) (by decide) i j).1
  exact n (Box.only f.a b (liftBox s f.ll) (disjoint_union_left.mpr
    ⟨f.al x s.sub,f.al y s.sub⟩) (by decide) (allMono subset_union_left u)
    (lock g) (allMono subset_union_right h) (lock k))

lemma endNotShadow (f : Frame G M L C E) (x : A ∈ C)
    (partner : 0 < cnt (allP A) (mate C A)) (u : p ∈ allP A)
    (z : active L E p) (n : p ≠ q) (k : q ∈ locks (mark L p)) (y : D ∈ C)
    (wq : Witness D q 1) : False := by
  obtain ⟨W,t,j⟩ := getBox wq
  obtain ⟨e,o⟩ := otherEnd f x u z n k y (allMono t.sub j)
  obtain ⟨r,i,Y,d,m,b⟩ := cntPos partner
  have ne : Y ≠ D := by rintro rfl; exact o r i b
  have s := z.2.1
  have h := (Box.add f.a (f.aa x) (f.aa d) (f.four.pw x d m) (by decide) i b).1
  have c := (Box.add f.a h (liftBox s f.ll) (disjoint_union_left.mpr ⟨f.al x s.sub,f.al d s.sub⟩)
    (by decide) (allMono subset_union_left u) (lock z.2.2)).1
  have dis : Disjoint (A ∪ Y ∪ mark L p) D := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨f.four.pw x y e, f.four.pw d y ne⟩,(f.al y s.sub).symm⟩
  exact Box.forbid f.a c (liftBox t (f.aa y).sub) (Disjoint.mono_right t.sub dis) rfl
    (allMono subset_union_right (lock k)) j

theorem noPairedTransfer (f : Frame G M L C E) (x : A ∈ C)
    (partner : 0 < cnt (allP A) (mate C A)) (multi : 2 ≤ cnt (allP A) (active L E)) :
    cnt (allP A) (oddEnd L C E) = 0 := by
  apply cntZero
  rintro p u ⟨z,q,k,n,D,y,h⟩
  obtain ⟨r,i,d⟩ := alt multi p
  obtain ⟨m,e⟩ := mem_filter.mp i
  have b : Duo L A E p r := ⟨u,z,m,e,d⟩
  have ne := (otherEnd f x u z n k y (mem_powersetCard.mpr (nv h))).1
  have dis : Disjoint (pref A L p r) D := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨f.four.pw x y ne,(f.al y z.2.1.sub).symm⟩,(f.al y e.2.1.sub).symm⟩
  exact endNotShadow f x partner u z n k y (nearTen f.a (duoTen f x b) (f.aa y).sub dis
    (allMono (subset_union_right.trans subset_union_left) (lock k)) h)

theorem manyCount (f : Frame G M L C E) (x : A ∈ C)
    (l : 2 ≤ cnt (allP A) (active L E)) :
    cnt (allP A) (full C E) + cnt (allP A) (oddEnd L C E) +
      cnt (allP A) (single L E) + cnt (allP A) (mate C A) ≤ 1 := by
  by_cases paired : 0 < cnt (allP A) (mate C A)
  · obtain ⟨p,i,u⟩ := cntPos (show 0 < cnt (allP A) (active L E) by omega)
    have quiet := quietMate f x i u paired
    have ns : cnt (allP A) (single L E) = 0 := cntZero fun q m z => quiet q m (atomSingle f z)
    have ny : cnt (allP A) (full C E) = 0 := cntZero fun q m z => quiet q m (multiFull f x l m z)
    rw [ny,ns,noPairedTransfer f x paired l]
    have := oneMate f x
    omega
  have h : cnt (allP A) (full C E) + cnt (allP A) (oddEnd L C E) =
      cnt (allP A) (fun q => full C E q ∨ oddEnd L C E q) :=
    cntAdd (fun _ => Iff.rfl) (fun _ a b => b.1.1 a.1.1)
  have j : cnt (allP A) (single L E) + cnt (allP A) (fun q => full C E q ∨ oddEnd L C E q) =
      cnt (allP A) (token L C E) := by
    apply cntAdd (fun _ => Iff.rfl)
    rintro _ a (b|b)
    · exact a.1 b.1.1
    exact freeShadow f.clean b.1.2.1 b.1.2.2 (.inl rfl) a.2
  have := multiToken f x l
  omega

lemma manyContact (f : Frame G M L C E) (x : A ∈ C)
    (k : 3 ≤ cnt (allP A) (hitB C E)) :
    cnt (allP A) (single L E) + cnt (allP A) (full C E) ≤ 1 := by
  rw [cntAdd (w:=fun p => single L E p ∨ full C E p) (fun _ => Iff.rfl) (fun _ m n => m.1 n.1.1)]
  apply le_trans _ (threeContact f.a (f.aa x) (contactA f x) rfl f.rem (f.rA x) k)
  exact cntMono fun _ _ m => m.elim (remoteSingle f) (remoteFull f)

lemma fromQuiet (f : Frame G M L C E) (x : A ∈ C) (h : Quiet A L E) :
    cnt (allP A) (single L E) = 0 ∧
     (2 ≤ cnt (allP A) (hitB C E) → cnt (allP A) (full C E) = 0) :=
  ⟨cntZero fun p i z => h p i (atomSingle f z),fun j => cntZero fun p i z => h p i (atomFull f x j i z)⟩

lemma slotsSum (f : Frame G M L C E) (x : A ∈ C) :
    cnt (allP A) (part C E) + cnt (allP A) (full C E) + cnt (allP A) (used L C E) ≤ 4 := by
  rw [cntAdd (w:=hitB C E) (by intro p;unfold part full;tauto) (fun _ h g => h.2 g.2),
    cntAdd (w:=slot L C E) (fun _ => Iff.rfl) (fun _ h g => g.1.1 h.1)]
  exact slots f x

end
end BES.Revision.Return
end
