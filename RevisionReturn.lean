module
public import RevisionBlocks
public import RevisionCosts
public import RevisionSevenSets
@[expose] public section
/-!
The local hypotheses of Lemma 8.3, row II. No run condition is needed
except the single 24,36 obstruction. The set l marks the long pairs
charged in the argument. The set v marks the additional pairs.
The rules are pointwise upper bounds and geometric restrictions.
-/
namespace BES.Revision.Return
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve Seven Eight Nine Ten
open BES.Revision.Blocks
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y H M P L : Fam α}
  {p q r : Finset α} {i j n m b : ℕ} {C E : Finset (Fam α)}
  {l v : Finset α → Prop} {w : Finset α → ℕ}

def Gap (L : Fam α) (p : Finset α) :=
  Three L p (mark L p) ∧ RowOne.anchored L (mark L p)

lemma gapIff (a : Clean L) : Gap L p ↔ ∃ R D, First L R D ∧ p ∈ locks (R ∪ D) := by
  constructor
  · rintro ⟨⟨_,k⟩,R,D,x,e⟩
    exact ⟨R,D,x,e ▸ k⟩
  rintro ⟨R,D,x,k⟩
  have b := (firstBox a x).1
  rw [Gap,markEq a b k]
  exact ⟨⟨b,k⟩,R,D,x,rfl⟩

lemma listedLong (h : ∃ F ∈ RowOne.usedFive L, p ∈ locks F) : Long L p := by
  obtain ⟨F,m,x⟩ := h
  obtain ⟨_,f,u⟩ := mem_filter.mp (mem_filter.mp m).1
  exact ⟨F,f,x,u p x⟩

lemma bothOfLong (y : Long L p) : both L p := by
  obtain ⟨S,s,x,T,t,h,_⟩ := y
  exact ⟨s.wit (lock x),t.wit (allMono h (lock x))⟩

def clearOf (L A : Fam α) (l : Finset α → Prop) :=
  ∀ q ∈ allP A, ¬ Witness L q 1 ∧ ¬ Gap L q ∧ ¬ l q

structure Rules (L : Fam α) (C E : Finset (Fam α)) (l v : Finset α → Prop)
    (w : Finset α → ℕ) : Prop where
  bound : ∀ p, w p ≤ 150
  tail : ∀ p, p ∉ near L → ¬ Gap L p → w p ≤ fee (l p) 30 + fee (v p) 3
  split : ∀ p, Own C E p → Gap L p → ¬ Ext L (mark L p) 5 →
    w p ≤ fee (used L C E p) 75 + fee (oddEnd L C E p) 75
  longs : ∀ p, l p → Long L p
  four : ∀ A ∈ C, ∀ p ∈ allP A, v p → clearOf L A l ∧ Quiet A L E
  six : ∀ B ∈ E, ∀ p ∈ allP B, v p → clearOf L B l

lemma Rules.cover (d : Rules L C E l v w) (p : Finset α) :
    w p ≤ fee (p ∈ near L) 150 + fee (Gap L p) 150 + fee (l p) 30 + fee (v p) 3 := by
  by_cases h : p ∈ near L
  · have := d.bound p
    unfold fee; rw [ite_eq_left h]; omega
  by_cases y : Gap L p
  · have := d.bound p
    unfold fee; rw [ite_eq_left y]; omega
  have := d.tail p h y
  omega

-- For accounting, one may overcharge a four-block whenever two
-- four-blocks meet the same six-block at the same pair.
def aFee (C E : Finset (Fam α)) (w : Finset α → ℕ) (p : Finset α) :=
  if inside E p then Ten.share C E p else w p

def aTotal (C E : Finset (Fam α)) (w : Finset α → ℕ) (A : Fam α) (p : Finset α) :=
  aFee C E w p + fee (mate C A p) 75

def bTotal (C E : Finset (Fam α)) (w : Finset α → ℕ) (p : Finset α) :=
  w p + fee (inside C p) (150 - Ten.share C E p)

def update (C E : Finset (Fam α)) (w : Finset α → ℕ) (p : Finset α) :=
  if inside C p ∨ inside E p then 150 else w p

-- Adapted from ElevenTotal. No information on w is needed here.
lemma countOwners (f : Frame G M L C E) (h : inside C p) :
    aFee C E w p + 150*(owners C p).card ≤
      150 + ∑ A ∈ owners C p, aTotal C E w A p := by
  obtain ⟨A,x,u⟩ := h
  by_cases g : mate C A p
  · obtain ⟨D,y,n,v⟩ := g
    have eq : owners C p = {A,D} := by
      ext X
      rw [owns,mem_insert,mem_singleton]
      refine ⟨fun ⟨z,w⟩ => ?_,?_⟩
      · by_cases m : A = X
        · exact .inl m.symm
        exact .inr (mateOne f x y z n m u v u w).1.symm
      rintro (rfl|rfl) <;> exact ⟨by assumption,by assumption⟩
    rw [eq,card_pair n,sum_pair n]
    unfold aTotal fee
    rw [ite_eq_left (show mate C A p from ⟨D,y,n,v⟩),ite_eq_left (show mate C D p from ⟨A,x,n.symm,u⟩)]
    omega
  have eq : owners C p = {A} := by
    ext D
    rw [owns,mem_singleton]
    refine ⟨fun ⟨y,v⟩ => ?_,by rintro rfl;exact ⟨x,u⟩⟩
    by_contra n
    exact g ⟨D,y,Ne.symm n,v⟩
  rw [eq,card_singleton,sum_singleton,aTotal]
  omega


lemma balance (f : Frame G M L C E) (p : Finset α) :
    w p + 150*(owners C p).card + 150*(owners E p).card ≤
    update C E w p + (∑ A ∈ owners C p, aTotal C E w A p) +
      ∑ _ ∈ owners E p, bTotal C E w p := by
  by_cases y : inside E p
  · obtain ⟨B,h,v⟩ := y
    have i : inside E p := ⟨B,h,v⟩
    rw [onlyB f h v,card_singleton,sum_singleton,bTotal,update,ite_eq_left
      (show inside C p ∨ inside E p from .inr i)]
    by_cases x : inside C p
    · have l := countOwners (w:=w) f x
      rw [aFee,ite_eq_left i] at l
      rw [fee,ite_eq_left x]
      omega
    rw [Eight.none x,card_empty]
    omega
  rw [Eight.none y,card_empty]
  by_cases x : inside C p
  · have l := countOwners (w:=w) f x
    rw [aFee,ite_eq_right y] at l
    simp only [update,x,true_or,ite_true]
    omega
  simp [update,x,y,Eight.none x]


end
end BES.Revision.Return
end
