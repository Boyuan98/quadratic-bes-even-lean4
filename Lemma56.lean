module
public import StepB
@[expose] public section
namespace BES.Growth
open Finset Block Chains Reserve TypeA TypeB Incidence
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}

structure Ready (G K F M : Fam α) (R : Finset (Fam α)) (k : ℕ) : Prop where
  length : 4 ≤ F.card ∧ 2*F.card ≤ k
  sole : Sole G F K
  pair : M.card = 2
  far : ∀ p ∈ M, p ∉ near G
  piece : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Piece G F K p q
  stock : Stock G F R
  limit : F.card + mass R < k
  cap : 1 ≤ mass R ∧ (5 ≤ F.card → F.card ≤ mass R+2)
  origin : Provenance G K F R
  parity : ¬ single R → F.card % 2 = 0

def TypeBLink (G K : Fam α) := Active G K ∧ ¬ Qualifies G K

theorem lemma56 (a : Adm k G) (hk : 8 ≤ k) (ev : Even k) (h : TypeBLink G K) :
    ∃ F M R, Ready G K F M R k := by
  obtain ⟨F,R,s⟩ := initial a hk h.1 h.2
  obtain ⟨T,L,p,q,b,n,i,j,x,y⟩ := finish a ev h.1 s
  have lo := b.lo
  have cap := b.cap
  have lim := b.lim
  have half : 2*T.card ≤ k := by
    have l := cap.2
    obtain ⟨z,e⟩ := ev
    omega
  have sz := ksize a (activeKernel h.1)
  have kt : Tight K := by
    obtain ⟨_,_,_,_,_,l,rfl⟩ := activeKernel h.1
    exact (kernel a hk l).2.1
  have all : ∀ r ∈ ({p,q} : Fam α), Mark T (whole T L) K r ∧ r ∉ near G := by
    intro r m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact ⟨i,x⟩
    · exact ⟨j,y⟩
  refine ⟨T,{p,q},L,⟨lo,half⟩,b.sole,by simp [n],fun r m => (all r m).2,?_,
    b.stock,b.lim,b.cap,b.origin,b.parity⟩
  intro r m u v ne
  have z := (all r m).1
  have w := (all u v).1
  have sub : T ⊆ whole T L := subset_union_left
  exact ⟨b.sub,b.tight,b.core,kt,sz,z.1,w.1,ne,z.2.1,w.2.1,
    fun A l => z.2.2 A (l.trans sub),fun A l => w.2.2 A (l.trans sub)⟩

theorem lemma57 (a : Adm k G) (hk : 8 ≤ k) (ev : Even k) (I : Finset (Fam α))
    (h : ∀ K ∈ I, TypeBLink G K) :
    ∃ F M W, (∀ K ∈ I, Ready G K (F K) (M K) (W K) k) ∧
      Marks G k I F id M W ∧ Forest I M ∧ I.card + (near G).card ≤ (V G).card.choose 2 := by
  have prep := fun K m => lemma56 a hk ev (h K m)
  choose! F M W w using prep
  have d : Marks G k I F id M W := by
    refine ⟨fun K m => (w K m).length,?_,fun K m => (w K m).pair,
      fun K m => (w K m).far,fun K m => (w K m).piece,fun K m => (w K m).stock,
      fun K m => (w K m).cap,fun K m => (w K m).parity⟩
    exact fun K m T z sub => (w T z).sole K sub (activeKernel (h K m).1)
  have f := forestB a ev d
  refine ⟨F,M,W,w,d,f,?_⟩
  have inc : ∀ K ∈ I, M K ⊆ (V G).powersetCard 2 \ near G := by
    intro K m p i
    obtain ⟨q,v,n⟩ := two (d.pair K m) p
    have t := d.piece K m p i q v n
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨t.pin.trans (monoV t.sub),t.left⟩,d.far K m p i⟩
  have b := forestCard f _ inc
  have s : near G ⊆ (V G).powersetCard 2 := filter_subset _ _
  have u := card_sdiff_add_card_eq_card s
  rw [card_powersetCard] at u
  omega
#print axioms lemma56
#print axioms lemma57
end BES.Growth
end
