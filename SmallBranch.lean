module
public import SmallShare
@[expose] public section
namespace BES.Small
open Finset Block Incidence GlobalCount
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α] {k n t i j : ℕ}
  {G B C D E A S T X Y R W : Fam α} {e f g p q z : Finset α}
  {I J : Finset (Fam α)}

def localSet (B : Fam α) := (diamonds B).filter (fun D => point D ∉ shadow B)

lemma localCount (a : Adm k G) (hk : 2 ≤ k) (b : Component G B) :
    B.card - 1 ≤ (localSet B).card := by
  obtain ⟨_,z,y⟩ := branchCount a b.conn b.sub (small a b hk).1.le
  have sub : near B \ shadow B ⊆ (localSet B).image point := by
    intro p m
    obtain ⟨i,o⟩ := mem_sdiff.mp m
    rcases nr.mp i with ⟨c,A,u,_,n,s⟩|⟨c,A,u,t,n,s⟩
    · obtain ⟨e,rfl⟩ := card_eq_one.mp n
      rw [singleV] at s
      exact (o (sh.mpr ⟨c,e,singleton_subset_iff.mp u,s⟩)).elim
    have h := dm.mpr ⟨u,t,n⟩
    have v := hole.mpr ⟨s,c,fun q => o (shadowMono u q)⟩
    rw [diamondHole a hk (dmMono b.sub h),mem_singleton] at v
    exact mem_image.mpr ⟨A,mem_filter.mpr ⟨h,by rwa [← v]⟩,v.symm⟩
  have q := (card_le_card sub).trans card_image_le
  rw [card_sdiff_of_subset (shNear (tripleSub a b.sub))] at q
  omega

def rate (k n : ℕ) := if n ≤ 2 then (if k = 6 then 25 else 1)
  else if n = 3 ∧ k = 6 then 36 else unit k

lemma localDue (a : Adm k G) (hk : k = 4 ∨ k = 6) (b : Component G B)
    (m : D ∈ localSet B) : rate k B.card ≤ due k G D := by
  obtain ⟨d,n⟩ := mem_filter.mp m
  obtain ⟨s,t,c⟩ := dm.mp d
  have r := shortBranch a (s.trans b.sub) t (.inr c)
  have l := (small a b (by omega)).1
  by_cases z : B.card ≤ 2
  · unfold rate due unit
    split_ifs <;> omega
  obtain ⟨T,u,y,g,w⟩ := grow a b r s (r:=3) (by omega) (by omega)
  have p := (branchCount a y (u.trans b.sub) (by omega)).1
  have e : Extends G D := ⟨T,u.trans b.sub,p,g,w,fun h => n (shadowMono u h)⟩
  rw [due,ite_eq_left e,rate,ite_eq_right z]
  by_cases o : B.card = 3
  · unfold unit
    split_ifs <;> omega
  obtain ⟨W,v,f,i,j⟩ := grow a b y u (r:=4) (by omega) (by omega)
  have q := (branchCount a f (v.trans b.sub) (by omega)).1
  have high : Tall G D := ⟨T,u.trans b.sub,y,g,w,W,v.trans b.sub,q,i,j⟩
  simp [o,high]

lemma branchSupply (a : Adm k G) (hk : k = 4 ∨ k = 6) (b : Component G B) :
    (B.card-1)*rate k B.card ≤ ∑ D ∈ diamonds B, due k G D := by
  have t := sum_le_sum (s:=localSet B) (fun _ h => localDue a hk b h)
  rw [sum_const,smul_eq_mul] at t
  exact (Nat.mul_le_mul_right _ (localCount a (by omega) b)).trans
    (t.trans (sum_le_sum_of_subset (filter_subset _ _)))

lemma richIn (a : Adm k G) (hk : 2 ≤ k) (b : Component G B)
    (big : 2 ≤ B.card) (h : e ∈ B) : Rich G e := by
  obtain ⟨T,s,r,y,c⟩ := grow a b (.one e) (singleton_subset_iff.mpr h)
    (by rw [card_singleton];omega) big
  exact ⟨T,s.trans b.sub,(branchCount a r (s.trans b.sub) (by omega)).1,
    singleton_subset_iff.mp y,.inl c⟩

lemma allowanceZero (a : Adm k G) (b : Component G B)
    (big : 2 ≤ B.card) (h : e ∈ B) : allowance k G e = 0 := by
  apply ite_eq_right
  rintro ⟨y,_⟩
  have ne : B ≠ {e} := fun eq => by rw [eq,card_singleton] at big;omega
  exact disjoint_left.mp (apart a b y ne) h (mem_singleton_self _)

end
end BES.Small
end
