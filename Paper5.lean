module
public import Theorem51
@[expose] public section
namespace BES.Growth
open Finset Block Chains Reserve TypeA TypeB Incidence
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}

theorem paper56 (a : Adm k G) (hk : 8 ≤ k) (ev : Even k)
    {E : Fam α} (l : Link G B D X Y p)
    (reach : (allPairs G).Reachable (.inl B) (.inl E)) (eb : E ≠ B) (ed : E ≠ D)
    (isB : X.card = 2 ∨ ∃ q ∈ gaps (X ∪ Y), q ∈ shadow G) :
    ∃ F M R, Ready G (X ∪ Y) F M R k := by
  refine lemma56 a hk ev ⟨⟨B,D,X,Y,p,E,l,rfl,reach,eb,ed⟩,?_⟩
  rintro ⟨B',D',X',Y',p',_,l',cx,eq,_,_,_,sep⟩
  rcases isB with big|⟨q,m,n⟩
  · have c := (gapInfo a hk l' cx).1
    rw [← eq,card_union_of_disjoint (Disjoint.mono l.x l.y (apart a l.b l.d l.ne)),big,l.dy] at c
    contradiction
  exact disjoint_left.mp sep m n

-- Applies to any simultaneous choice of pieces and marks, including parallel edges.
theorem paper57 (a : Adm k G) (ev : Even k) (I : Finset (Fam α))
    (F M : Fam α → Fam α) (W : Fam α → Finset (Fam α))
    (kernels : ∀ K ∈ I, Kernel G K) (w : ∀ K ∈ I, Ready G K (F K) (M K) (W K) k) :
    Forest I M ∧ I.card + (near G).card ≤ (V G).card.choose 2 := by
  have d : Marks G k I F id M W :=
    ⟨fun K m => (w K m).length,fun K m T z sub => (w T z).sole K sub (kernels K m),
     fun K m => (w K m).pair,fun K m => (w K m).far,fun K m => (w K m).piece,
     fun K m => (w K m).stock,fun K m => (w K m).cap,fun K m => (w K m).parity⟩
  have f := forestB a ev d
  refine ⟨f,?_⟩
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

theorem paper51 (a : Adm k G) (hk : 8 ≤ k) (ev : Even k) :
    3*(pairs G (k/2)).card ≥ 8*G.card + ((pairs G (k/2)) \ pairs G 2).card :=
  theorem51 a hk ev

theorem limit51 (hk : 8 ≤ k) (ev : Even k) (red : Reduction k) :
    ∃ c : ℝ, Filter.Tendsto (density k) Filter.atTop (nhds c) ∧ c ≤ 3/16 :=
  ⟨_,red,upper51 hk ev⟩
#print axioms paper56
#print axioms paper57
#print axioms paper51
#print axioms limit51
end BES.Growth
end
