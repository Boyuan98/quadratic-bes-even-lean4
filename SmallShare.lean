module
public import SmallPrice
@[expose] public section
namespace BES.Small
open Finset Block Incidence GlobalCount
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α] {k n t i j : ℕ}
  {G B C D E A S T X Y R W : Fam α} {e f g p q z : Finset α}
  {I J : Finset (Fam α)}

def linked (G : Fam α) := (diamonds G).filter (fun D => point D ∈ shadow G)
def home (G D : Fam α) : Finset α :=
  if h : ∃ e, Host G D e then h.choose else ∅

lemma hasHome (m : D ∈ linked G) : Host G D (home G D) := by
  obtain ⟨d,v⟩ := mem_filter.mp m
  obtain ⟨_,e,w,s⟩ := sh.mp v
  have l : ∃ e, Host G D e := ⟨e,d,w,s⟩
  rw [home,dite_eq_left l]
  exact l.choose_spec

def group (G : Fam α) (e : Finset α) := (linked G).filter (fun D => home G D = e)

lemma groupHost (m : D ∈ group G e) : Host G D e :=
  (mem_filter.mp m).2 ▸ hasHome (mem_filter.mp m).1

lemma groupSize (a : Adm k G) (hk : k = 4 ∨ k = 6) (i : e ∈ G) :
    (group G e).card ≤ 3*(k/2-1) := by
  have sub : group G e ⊆ (e.powersetCard 2).biUnion (fiber G) := by
    intro D m
    have h := groupHost m
    have pc := (pointInfo a (by omega) h.mem).1.pair
    exact mem_biUnion.mpr ⟨point D,mem_powersetCard.mpr ⟨h.covers,pc⟩,fb.mpr ⟨h.mem,rfl⟩⟩
  have l := (card_le_card sub).trans card_biUnion_le
  apply l.trans
  have u := sum_le_sum (s:=e.powersetCard 2) (fun q _ => fiberBound a hk q)
  rwa [sum_const,smul_eq_mul,card_powersetCard,a.1 e i,show Nat.choose 3 2=3 by decide] at u

def slots (k : ℕ) (G D : Fam α) :=
  if k = 6 then holes (bunch D (home G D)) else ∅

def used (k : ℕ) (G D : Fam α) := ∑ q ∈ slots k G D, spare k G q
def deficit (k : ℕ) (G D : Fam α) := due k G D - used k G D
def allowance (k : ℕ) (G : Fam α) (e : Finset α) :=
  if Component G {e} ∧ Rich G e then bonus k else 0

lemma zeroDeficit (a : Adm k G) (hk : k = 4 ∨ k = 6) (m : D ∈ group G e)
    (l : ¬ Closed G (bunch D e)) : deficit k G D = 0 := by
  have h := groupHost m
  have t := (h.four a (by omega) l).1
  have r : k = 6 := by omega
  subst k
  have w := (dueMax 6 G D).trans (h.spare61 a (h.openHard a l))
  unfold deficit used slots
  rw [(mem_filter.mp m).2,ite_eq_left rfl]
  exact Nat.sub_eq_zero_of_le w

lemma oneDeficit (a : Adm k G) (hk : k = 4 ∨ k = 6) (m : D ∈ group G e)
    (c : Closed G (bunch D e)) : deficit k G D ≤ bonus k := by
  have h := groupHost m
  have v := h.noExtend a (by omega) c
  rcases hk with rfl|rfl
  · rw [deficit,due,ite_eq_right v,bonus]
    norm_num
    omega
  have t := h.spare12 a c
  rw [deficit,due,ite_eq_right v,used,slots,(mem_filter.mp m).2,bonus]
  simp only [↓reduceIte]
  omega

lemma manyDeficit (a : Adm k G) (hk : k = 4 ∨ k = 6) (m : D ∈ group G e)
    (y : 2 ≤ (group G e).card) : deficit k G D ≤ (if k = 6 then 3 else 1) := by
  by_cases c : Closed G (bunch D e)
  · have h := groupHost m
    have v := h.noExtend a (by omega) c
    rcases hk with rfl|rfl
    · rw [deficit,due,ite_eq_right v]
      simp
    have b := card_erase_add_one m
    obtain ⟨E,g⟩ := card_pos.mp (show 0 < ((group G e).erase D).card by omega)
    obtain ⟨n,u⟩ := mem_erase.mp g
    have r := h.spare22 a c (groupHost u) n.symm
    rw [deficit,due,ite_eq_right v,used,slots,(mem_filter.mp m).2]
    simp only [↓reduceIte]
    omega
  rw [zeroDeficit a hk m c]
  omega

lemma groupSum (a : Adm k G) (hk : k = 4 ∨ k = 6) (i : e ∈ G) :
    (∑ D ∈ group G e, deficit k G D) ≤ allowance k G e := by
  by_cases b : ∃ D ∈ group G e, Closed G (bunch D e)
  · obtain ⟨D,m,c⟩ := b
    have h := groupHost m
    rw [allowance,ite_eq_left ⟨h.closedEdge a (by omega) c,h.rich a (by omega)⟩]
    by_cases y : 2 ≤ (group G e).card
    · have z := sum_le_sum (s:=group G e) (fun _ n => manyDeficit a hk n y)
      rw [sum_const,smul_eq_mul] at z
      have t := groupSize a hk i
      apply z.trans
      rcases hk with rfl|rfl <;> norm_num [bonus] at * <;> omega
    have v := card_pos.mpr (show (group G e).Nonempty from ⟨D,m⟩)
    obtain ⟨E,u⟩ := card_eq_one.mp (show (group G e).card = 1 by omega)
    have z := m
    rw [u,mem_singleton] at z
    subst E
    rw [u,sum_singleton]
    exact oneDeficit a hk m c
  push Not at b
  rw [sum_eq_zero fun D m => zeroDeficit a hk m (b D m)]
  omega

lemma totalDeficit (a : Adm k G) (hk : k = 4 ∨ k = 6) :
    (∑ D ∈ linked G, deficit k G D) ≤ ∑ e ∈ G, allowance k G e := by
  have v : ∀ D ∈ linked G, home G D ∈ G := fun _ m => (hasHome m).edge
  rw [← sum_fiberwise_of_maps_to v]
  exact sum_le_sum fun _ i => groupSum a hk i

end
end BES.Small
end
