module
public import TreeIdeal
@[expose] public section
namespace BES.Tree
open Finset
open scoped Classical
noncomputable section
variable {I J K B S T H : Shape} {p q r : Node} {i j l n m : ℕ}

variable {d : Node → Prop}

def OK (d : Node → Prop) (I : Shape) := ∀ p ∈ I, d p
def success (d : Node → Prop) (n : ℕ) := (state ∅ n 1).filter (OK d)
def query (d : Node → Prop) (n : ℕ) := (state ∅ n 1).filter (fun I => OK d (prev I))
def miss (d : Node → Prop) (n : ℕ) := (query d n).filter (fun I => ¬ d (key I))
def pack (d : Node → Prop) (n : ℕ) := ((forest n).filter (OK d)).biUnion id
def fail (d : Node → Prop) (n : ℕ) := (forest n).filter (fun I => OK d (prev I) ∧ ¬ d (key I))

lemma qry : I ∈ query d n ↔ (main I ∧ I.card = n) ∧ OK d (prev I) := by
  simp only [query,mem_filter,st]
lemma succMem : I ∈ success d n ↔ (main I ∧ I.card = n) ∧ OK d I := by
  simp only [success,mem_filter,st]
lemma failMem : I ∈ fail d n ↔ (main I ∧ I.card ≤ n) ∧ OK d (prev I) ∧ ¬ d (key I) := by
  simp only [fail,mem_filter,fstMem]
lemma packGood (d : Node → Prop) (n : ℕ) : Good (pack d n) :=
  big fun _ m => (fstMem.mp (mem_filter.mp m).1).1.1
lemma packOK (d : Node → Prop) (n : ℕ) : OK d (pack d n) := by
  intro p m
  obtain ⟨I,v,w⟩ := mem_biUnion.mp m
  exact (mem_filter.mp v).2 _ w
lemma packMem : p ∈ pack d n ↔ ∃ I, (main I ∧ I.card ≤ n) ∧ OK d I ∧ key I = p := by
  constructor
  · intro m
    obtain ⟨J,y,v⟩ := mem_biUnion.mp m
    obtain ⟨u,w⟩ := mem_filter.mp y
    obtain ⟨t,l⟩ := fstMem.mp u
    obtain ⟨I,s,g,e⟩ := principal t.1 v
    exact ⟨_,⟨g,(card_le_card s).trans l⟩,fun _ r => w _ (s r),e⟩
  rintro ⟨I,⟨g,l⟩,w,rfl⟩
  exact mem_biUnion.mpr ⟨I,mem_filter.mpr ⟨fstMem.mpr ⟨g,l⟩,w⟩,g.mem⟩
lemma inPack (g : Good I) (w : OK d I) (l : I.card ≤ n) : I ⊆ pack d n := by
  intro p y
  obtain ⟨J,s,t,e⟩ := principal g y
  exact packMem.mpr ⟨_,⟨t,(card_le_card s).trans l⟩,fun _ u => w _ (s u),e⟩

lemma keyCount (s : Finset Shape) (h : ∀ I ∈ s, main I) : (s.image key).card = s.card :=
  card_image_of_injOn (fun _ x _ y e => (h _ x).uniq (h _ y) e)
lemma nSuccess (d : Node → Prop) (n : ℕ) : (success d n).card ≤ (pack d n).card := by
  rw [← keyCount _ (fun _ m => (succMem.mp m).1.1)]
  apply card_le_card
  intro p m
  obtain ⟨I,y,rfl⟩ := mem_image.mp m
  obtain ⟨⟨g,e⟩,w⟩ := succMem.mp y
  exact inPack g.1 w e.le g.mem

lemma partitionQ (d : Node → Prop) (n : ℕ) :
    (query d n).card = (success d n).card + (miss d n).card := by
  have e : (query d n).filter (fun I => d (key I)) = success d n := by
    ext I
    rw [mem_filter,qry,succMem]
    constructor
    · rintro ⟨⟨⟨g,l⟩,w⟩,t⟩
      refine ⟨⟨g,l⟩,fun q m => ?_⟩
      by_cases h : q = key I
      · rwa [h]
      exact w q (mem_erase.mpr ⟨h,m⟩)
    rintro ⟨⟨g,l⟩,w⟩
    exact ⟨⟨⟨g,l⟩,fun q m => w _ (mem_erase.mp m).2⟩,w _ g.mem⟩
  rw [← e]
  exact (card_filter_add_card_filter_not (s:=query d n) (fun I => d (key I))).symm

def nextSet (I : Shape) := (outs ∅ I 1).image (fun p => insert p I)
lemma nextMem (g : main I) (m : J ∈ nextSet I) : main J ∧ prev J = I := by
  obtain ⟨p,u,rfl⟩ := mem_image.mp m
  obtain ⟨h,y⟩ := mem_filter.mp u
  have b : main (insert p I) := ⟨g.1.step h,by simpa [live] using y⟩
  have e := card_le_one.mp b.2.le _ b.last p (freshLeaf g.1 h)
  exact ⟨b,by rw [prev,e,erase_insert (legalInfo h).2.2]⟩

lemma nextCard (g : main I) : (nextSet I).card = 4*I.card-2 := by
  have t := outFormula (B:=∅) (abv.mpr ⟨⟨g.1,rfl⟩,empty_subset _⟩) 0
  have c : (live ∅ I).card = 1 := by simp [live,g.2]
  simp [c,n1] at t
  rw [nextSet,card_image_of_injOn,t]
  · have := g.pos;omega
  intro p h q _ e
  dsimp only at e
  exact (mem_insert.mp (show p ∈ insert q I from e ▸ mem_insert_self _ _)).resolve_right
    (legalInfo (mem_filter.mp h).1).2.2

theorem growth (d : Node → Prop) (n : ℕ) :
    (success d n).card * (4*n-2) ≤ (query d (n+1)).card := by
  have w : (success d n : Set Shape).PairwiseDisjoint nextSet := by
    intro I x J y e
    exact disjoint_left.mpr fun _ u v =>
      e ((nextMem (succMem.mp x).1.1 u).2.symm.trans (nextMem (succMem.mp y).1.1 v).2)
  have s : (success d n).biUnion nextSet ⊆ query d (n+1) := by
    apply biUnion_subset.mpr
    intro I h J v
    obtain ⟨⟨g,c⟩,t⟩ := succMem.mp h
    obtain ⟨b,e⟩ := nextMem g v
    exact qry.mpr ⟨⟨b,by rw [← b.sz,e,c]⟩,by rwa [e]⟩
  have r : ∀ I ∈ success d n, (nextSet I).card = 4*n-2 := fun _ h => by
    rw [nextCard (succMem.mp h).1.1,(succMem.mp h).1.2]
  have y := card_le_card s
  rwa [card_biUnion w,sum_congr rfl r,sum_const,smul_eq_mul] at y

end
end BES.Tree
end
