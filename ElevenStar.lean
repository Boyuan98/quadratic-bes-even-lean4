module
public import ElevenLong
@[expose] public section
namespace BES.Ten
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k n m b u : ℕ} {I C E : Finset (Fam α)}

def rich (C E : Finset (Fam α)) (p : Finset α) :=
  ∃ B ∈ E, p ∈ allP B ∧ 3 ≤ (meet B C).card

lemma star (f : Frame G M L C E) (x : A ∈ C) (u : p ∈ allP A)
    (h : B ∈ E) (v : p ∈ allP B) (l : 3 ≤ (meet B C).card) :
    ∃ X, Span G X 18 ∧ A ⊆ X ∧ Disjoint X L ∧ ∀ T ∈ E, B ≠ T → Disjoint X T := by
  obtain ⟨q,w,n⟩ := alt (show 2 ≤ (meet B C).card by omega) p
  obtain ⟨r,z,k,g⟩ := extra l p q
  obtain ⟨y,D,c,t⟩ := mem_filter.mp w
  obtain ⟨b,H,e,i⟩ := mem_filter.mp z
  have s := f.six.block _ h
  have ad : A ≠ D := by
    rintro rfl
    exact n (Box.only f.a s (f.aa x) (f.ab x h).symm (by decide) v u y t)
  have ah : A ≠ H := by
    rintro rfl
    exact k (Box.only f.a s (f.aa x) (f.ab x h).symm (by decide) v u b i)
  have dh : D ≠ H := by
    rintro rfl
    exact g (Box.only f.a s (f.aa c) (f.ab c h).symm (by decide) y t b i)
  have j := (spanBox (f.aa x)).join (spanBox s) (f.ab x h) u v
  have a1 := j.join (spanBox (f.aa c)) (disjoint_union_left.mpr ⟨f.four.pw x c ad,(f.ab c h).symm⟩)
    (allMono subset_union_right y) t
  have a2 := a1.join (spanBox (f.aa e)) (disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨f.four.pw x e ah,(f.ab e h).symm⟩,f.four.pw c e dh⟩)
    (allMono (subset_union_right.trans subset_union_left) b) i
  exact ⟨_,a2,(subset_union_left.trans subset_union_left).trans subset_union_left,
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨f.al x Subset.rfl,f.bl h Subset.rfl⟩,f.al c Subset.rfl⟩,f.al e Subset.rfl⟩,
    fun _ m ne => disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨f.ab x m,f.six.pw h m ne⟩,f.ab c m⟩,f.ab e m⟩⟩

lemma otherB (f : Frame G M L C E) (x : A ∈ C) (h : B ∈ E) (v : p ∈ allP B)
    (u : p ∈ allP A) (y : D ∈ E) (t : q ∈ allP D) (w : q ∈ allP A) (n : p ≠ q) :
    B ≠ D := by
  rintro rfl
  exact n (Box.only f.a (f.aa x) (f.six.block _ h) (f.ab x h) (by decide) u v w t)

-- Even three contacts suffice if one meets a block with at least three contacts.
theorem noStar (a : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E) (x : A ∈ C)
    (l : 3 ≤ cnt (allP A) (hitB C E)) (u : p ∈ allP A) (v : rich C E p)
    (w : q ∈ allP A) (z : active L E q) (e : Ext L (mark L q) 5)
    (k : r ∈ allP A) (j : single L E r) : False := by
  obtain ⟨B,h,b,c⟩ := v
  obtain ⟨X,t,inc,dis,more⟩ := star f x u h b c
  obtain ⟨W,g,sub⟩ := e
  have qw := allMono sub (lock z.2.2)
  obtain ⟨T,y,rt⟩ := getBox ((shOne f.clean.a).mp j.2)
  have ne : q ≠ r := by rintro rfl; exact freeShadow f.clean z.2.1 z.2.2 (.inl rfl) j.2
  have dt := apartOn f.a (f.aa x) (liftBox g f.ll) (liftBox y f.ll) (f.al x g.sub)
    (f.al x y.sub) (by decide) ne w qw k rt
  have y1 := t.join (spanBox (liftBox g f.ll)) (Disjoint.mono_right g.sub dis) (allMono inc w) qw
  have y2 := y1.join (spanBox (liftBox y f.ll)) (disjoint_union_left.mpr
    ⟨Disjoint.mono_right y.sub dis,dt⟩) (allMono (inc.trans subset_union_left) k) rt
  have dp : ∀ D ∈ E, B ≠ D → Disjoint (X ∪ W ∪ T) D :=
    fun _ m n => disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨more _ m n,(f.bl m g.sub).symm⟩,(f.bl m y.sub).symm⟩
  obtain ⟨p₁,m₁,n₁⟩ := alt (show 2 ≤ ((allP A).filter (hitB C E)).card from le_trans (by decide) l) p
  obtain ⟨p₂,m₂,n₂,n₃⟩ := extra l p p₁
  obtain ⟨u₁,⟨D,d,v₁⟩,_⟩ := mem_filter.mp m₁
  obtain ⟨u₂,⟨H,o,v₂⟩,_⟩ := mem_filter.mp m₂
  have i : A ⊆ X ∪ W ∪ T := (inc.trans subset_union_left).trans subset_union_left
  have y3 := y2.join (spanBox (f.six.block _ d)) (dp D d (otherB f x h b u d v₁ u₁ n₁))
    (allMono i u₁) v₁
  have y4 := y3.join (spanBox (f.six.block _ o)) (disjoint_union_left.mpr
    ⟨dp H o (otherB f x h b u o v₂ u₂ n₂),f.six.pw d o (otherB f x d v₁ u₁ o v₂ u₂ n₃)⟩)
    (allMono (i.trans subset_union_left) u₂) v₂
  exact no2436 a hm y2 y4 (subset_union_left.trans subset_union_left)

end
end BES.Ten
end
