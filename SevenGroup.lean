module
public import SevenPool
@[expose] public section
namespace BES.Seven
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k : ℕ}

def raw (G D : Fam α) := near D \ shadow G
def grants (G D : Fam α) := (centers G).filter fun K => D ⊆ K ∧ 2 ≤ D.card
def roots (G D : Fam α) := (branches G).filter fun R => R.card = 1 ∧
  ∃ K ∈ grants G D, R ⊆ K ∧ ¬ Friend G K
lemma compBound (a : Clean G) (b : Component G D) :
    1 ≤ D.card ∧ D.card ≤ 3 ∧ Tight D ∧ (shadow D).card = 2*D.card+1 ∧
      3*D.card ≤ (near D).card := by
  obtain ⟨l,t⟩ := small a.a b (by decide)
  refine ⟨card_pos.mpr t.1,?_,branchCount a.a b.conn b.sub l.le⟩
  by_contra! bad
  obtain ⟨e,m⟩ := t.1
  obtain ⟨J,h,c,_,n⟩ := grow a.a b (.one e) (singleton_subset_iff.mpr m) (r:=4)
    (by simp) bad
  exact (a.ban J (h.trans b.sub) (branchCount a.a c (h.trans b.sub) (by omega)).1).1 n
lemma disRaw (a : Clean G) :
    (branches G : Set (Fam α)).PairwiseDisjoint (raw G) := by
  intro B h D g n
  have b := branchMem.mp h
  have d := branchMem.mp g
  apply disjoint_left.mpr
  intro p x y
  obtain ⟨u,m⟩ := mem_sdiff.mp x
  obtain ⟨v,_⟩ := mem_sdiff.mp y
  obtain ⟨S,⟨i,r,c⟩,xS⟩ := getBox ((nr.mp u).resolve_left (fun w =>
    m (shadowMono b.sub ((shOne (restricted a.a b.sub)).mpr w))))
  obtain ⟨T,⟨j,z,k⟩,xT⟩ := getBox ((nr.mp v).resolve_left (fun w =>
    m (shadowMono d.sub ((shOne (restricted a.a d.sub)).mpr w))))
  have f := (Box.add a.a (show Box G S 2 from ⟨i.trans b.sub,r,c⟩)
    (show Box G T 2 from ⟨j.trans d.sub,z,k⟩) (Disjoint.mono i j (apart a.a b d n))
    (by decide) xS xT).1
  exact (a.ban _ f.sub f.t).1 f.c

lemma triBox (h : S ∈ centers G) : Box G S 3 :=
  ⟨mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2.1,(mem_filter.mp h).2.2⟩
lemma disGrant (a : Clean G) :
    (branches G : Set (Fam α)).PairwiseDisjoint (grants G) := by
  intro B h D g n
  apply disjoint_left.mpr
  intro K x y
  obtain ⟨m,u,v⟩ := mem_filter.mp x
  obtain ⟨_,r,l⟩ := mem_filter.mp y
  have z := card_le_card (union_subset u r)
  rw [card_union_of_disjoint (apart a.a (branchMem.mp h) (branchMem.mp g) n),(triBox m).c] at z
  omega
lemma disRoot (a : Clean G) :
    (branches G : Set (Fam α)).PairwiseDisjoint (roots G) := by
  intro B h D g n
  apply disjoint_left.mpr
  intro R x y
  obtain ⟨_,c,S,m,u,v⟩ := mem_filter.mp x
  obtain ⟨_,_,T,r,l,_⟩ := mem_filter.mp y
  have z := disGrant a h g n
  exact v ⟨T,triBox (mem_filter.mp r).1,fun e => disjoint_left.mp z (e ▸ m) r,
    not_disjoint_iff_nonempty_inter.mpr ((card_pos.mp (by omega : 0 < R.card)).mono (subset_inter u l))⟩

lemma coverRoot (a : Clean G) (d : Component G D) (c : D.card = 2)
    (pD : p ∈ near D) (o : p ∉ shadow D) (m : p ∈ shadow G) :
    ∃ R, Component G R ∧ R.card = 1 ∧ R ∪ D ∈ grants G D ∧ (locks (R ∪ D)).card = 2 := by
  obtain ⟨pc,e,he,pe⟩ := sh.mp m
  obtain ⟨R,b,h⟩ := componentExists a.a he
  have y := sh.mpr (show p.card = 2 ∧ ∃ e ∈ R, p ⊆ e from ⟨pc,e,h,pe⟩)
  have ne : R ≠ D := by rintro rfl;exact o y
  have s : Box G D 2 := ⟨d.sub,(compBound a d).2.2.1,c⟩
  have x : p ∈ allP D := mem_powersetCard.mpr (nv pD)
  have k : R.card = 1 := by
    have l := (compBound a b).1
    by_contra bad
    obtain ⟨J,u,t,v,z⟩ := choosePart a.a b (by decide) (shNear (tripleSub a.a b.sub) y)
      (r:=2) (by decide) (by omega) (.inl le_rfl)
    have f := (Box.add a.a (show Box G J 2 from ⟨u.trans b.sub,t,z⟩) s
      (Disjoint.mono_left u (apart a.a b d ne)) (by decide) (mem_powersetCard.mpr ⟨v,pc⟩) x).1
    exact (a.ban _ f.sub f.t).1 f.c
  have r : Link G R D R D p := ⟨b,d,ne,Subset.rfl,Subset.rfl,(compBound a b).2.2.1,
    s.t,pc,pe.trans (edgeV h),(nv pD).1,.inl k,c,o⟩
  obtain ⟨u,t,_⟩ := kernel a.a (by decide) r
  obtain ⟨z,l,g⟩ := gapInfo a.a (by decide) r k
  refine ⟨R,b,k,mem_filter.mpr ⟨center (show Box G (R ∪ D) 3 from ⟨u,t,z⟩)
    u,subset_union_right,c.ge⟩,?_⟩
  have eq : locks (R ∪ D) = gaps (R ∪ D) := by
    ext q
    exact ⟨fun y => mem_sdiff.mpr ⟨lock y,fun h => freeShadow a
      (show Box G (R ∪ D) 3 from ⟨u,t,z⟩) y (.inl rfl) (shadowMono u h)⟩,
      fun y => mem_filter.mpr ⟨(mem_sdiff.mp y).1,g q y⟩⟩
  rw [eq,l]

lemma missing (a : Clean G) (d : Component G D) (c : D.card = 3) :
    shadow G ∩ near D ⊆ shadow D := by
  intro p x
  obtain ⟨m,y⟩ := mem_inter.mp x
  obtain ⟨pc,e,he,u⟩ := sh.mp m
  by_cases h : e ∈ D
  · exact sh.mpr ⟨pc,e,h,u⟩
  have b := (Box.add a.a (show Box G D 3 from ⟨d.sub,(compBound a d).2.2.1,c⟩)
    (show Box G {e} 1 from ⟨singleton_subset_iff.mpr he,singleT (a.a.1 _ he),card_singleton _⟩)
    (by simpa using h) (by decide) (mem_powersetCard.mpr (nv y))
    (mem_powersetCard.mpr ⟨by rwa [singleV],pc⟩)).1
  exact ((a.ban _ b.sub b.t).1 b.c).elim

lemma groupCost (a : Clean G) {ρ : Pay α} (fair : Fair ρ) (d : Component G D) :
    92*D.card + (if D.card = 1 then 1 else 0) ≤ 31*(shadow D).card + 29*(raw G D).card +
      (∑ K ∈ grants G D, income G ρ K) + (roots G D).card := by
  obtain ⟨lo,hi,t,shc,nc⟩ := compBound a d
  have inc : near D ⊆ shadow G ∩ near D ∪ raw G D := by
    intro p h
    by_cases x : p ∈ shadow G
    · exact mem_union_left _ (mem_inter.mpr ⟨x,h⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨h,x⟩)
  have l := (card_le_card inc).trans (card_union_le _ _)
  split
  · omega
  next n =>
    by_cases c : D.card = 2
    · by_cases h : 1 ≤ (raw G D).card
      · omega
      obtain ⟨p,m,o⟩ := exists_mem_notMem_of_card_lt_card (show (shadow D).card < (near D).card by omega)
      have w : p ∈ shadow G := by
        by_contra g
        exact h (card_pos.mpr ⟨p,mem_sdiff.mpr ⟨m,g⟩⟩)
      obtain ⟨R,b,r,k,z⟩ := coverRoot a d c m o w
      obtain ⟨u,v⟩ := primaryIncome a fair (triBox (mem_filter.mp k).1) z
      have := single_le_sum (f:=income G ρ) (fun _ _ => Nat.zero_le _) k
      by_cases g : Friend G (R ∪ D)
      · have := v g;omega
      have j : R ∈ roots G D := mem_filter.mpr ⟨branchMem.mpr b,r,_,k,subset_union_left,g⟩
      have := card_pos.mpr (show (roots G D).Nonempty from ⟨R,j⟩)
      omega
    have e : D.card = 3 := by omega
    have b : Box G D 3 := ⟨d.sub,t,e⟩
    have := card_le_card (missing a d e)
    by_cases h : 3 ≤ (raw G D).card
    · omega
    have z := b.count
    rw [show Nat.choose (3+2) 2 = 10 by decide] at z
    obtain ⟨p,x,y⟩ := exists_mem_notMem_of_card_lt_card (show (near D).card < (allP D).card by omega)
    have u := notNearLock a.a b x y
    have lc : (locks D).card ≤ 1 := by
      have inc : locks D ⊆ allP D \ near D := by
        intro q m
        refine mem_sdiff.mpr ⟨lock m,?_⟩
        intro v
        obtain ⟨_,_,dis,_,_⟩ := nearExt a b m (nearMono d.sub v)
        rcases nr.mp v with ⟨_,A,j,t,k,y⟩|⟨_,A,j,t,k,y⟩ <;>
          have w := card_le_card ((mem_filter.mp m).2 A j t y) <;> omega
      have w := card_le_card inc
      rw [card_sdiff_of_subset (show near D ⊆ allP D from filter_subset _ _)] at w
      omega
    have pay : 1 ≤ mid G ρ p := by
      rw [midEq a b u,price]
      split_ifs <;> omega
    have i := single_le_sum (f:=mid G ρ) (fun _ _ => Nat.zero_le _) u
    have j : D ∈ grants G D := mem_filter.mpr ⟨center b d.sub,Subset.rfl,by omega⟩
    have r := single_le_sum (f:=income G ρ) (fun _ _ => Nat.zero_le _) j
    unfold income at r
    unfold income
    omega

end
end BES.Seven
end
