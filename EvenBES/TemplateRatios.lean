module
public import TemplateUnion
public import PaperPairs
@[expose] public section
/-! The two coordinates count edges and pairs in the support graph.
    Recode all finite sets in the natural numbers to avoid any size issue. -/
namespace BES.Templates
open Finset Filter Topology Construct Seeds
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {F : Fam α} {k n e p u v : ℕ}

def feasible (k e p : ℕ) := ∃ F : System, Adm k F ∧ F.Nonempty ∧
    F.card = e ∧ (pairs F (k/2)).card = p

def ratios (k : ℕ) := {x : ℝ | ∃ e p : ℕ, feasible k e p ∧ x = (e:ℝ)/(2*(p:ℝ))}

lemma onNaturals (a : Adm k F) (ne : F.Nonempty) :
    feasible k F.card (pairs F (k/2)).card := recodePairs a ne (k/2)

lemma positive (hk : 2 ≤ k) (h : feasible k e p) : 0 < e ∧ 0 < p := by
  obtain ⟨F,a,n,rfl,rfl⟩ := h
  exact ⟨card_pos.mpr n,nonemptyPairs hk a n⟩

lemma upper (hk : 2 ≤ k) (h : feasible k e p) : (e:ℝ)/(2*(p:ℝ)) ≤ piBES k := by
  obtain ⟨F,a,n,rfl,rfl⟩ := h
  exact theorem22 hk a n

theorem supremum (hk : 2 ≤ k) : IsLUB (ratios k) (piBES k) := by
  constructor
  · rintro _ ⟨e,p,h,rfl⟩
    exact upper hk h
  intro x hx
  by_contra! lt
  have pos : 0 < piBES k := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/6) (limitFloor hk)
  have lb := (tendsto_order.mp (theorem21 hk).2.2).1 (max x 0) (max_lt lt pos)
  obtain ⟨n,b⟩ := lb.exists
  obtain ⟨F,a,eq,_⟩ := attains (admNil (α:=Fin n) k)
  rw [admDensity,← eq] at b
  have f : F.Nonempty := by
    by_contra neg
    have h := (le_max_right x 0).trans_lt b
    simp [not_nonempty_iff_eq_empty.mp neg] at h
  have c := onNaturals a f
  have pp : (0:ℝ) < (pairs F (k/2)).card := by exact_mod_cast (positive hk c).2
  have u := card_le_card (subset_univ (V F))
  rw [card_univ,Fintype.card_fin] at u
  have cap : 2*((pairs F (k/2)).card:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast (Nat.mul_le_mul_left 2 ((pcount F (k/2)).trans
      (Nat.choose_le_choose 2 u))).trans (twiceChoose n)
  exact ((le_max_left x 0).trans_lt b).not_ge
    ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) cap).trans
      (hx ⟨_,_,c,rfl⟩))

lemma add (x : feasible k e p) (y : feasible k u v) :
    feasible k (e+u) (p+v) := by
  obtain ⟨F,a,n,rfl,rfl⟩ := x
  obtain ⟨G,b,_,rfl,rfl⟩ := y
  let f : ℕ → ℕ ⊕ ℕ := Sum.inl
  let g : ℕ → ℕ ⊕ ℕ := Sum.inr
  have i : Function.Injective f := fun _ _ => Sum.inl.inj
  have j : Function.Injective g := fun _ _ => Sum.inr.inj
  have s : Disjoint (V (warp f F)) (V (warp g G)) := by
    rw [warpV,warpV]
    apply disjoint_left.mpr
    intro z m t
    obtain ⟨_,_,rfl⟩ := mem_image.mp m
    obtain ⟨_,_,eq⟩ := mem_image.mp t
    cases eq
  obtain ⟨h,edges,pairsEq⟩ := combine (warpAdm i.injOn a) (warpAdm j.injOn b)
    (by rw [disjoint_iff_inter_eq_empty.mp s];simp) (show k/2 ≤ k by omega)
  have z : (warp f F ∪ warp g G).Nonempty := (image_nonempty.mpr n).mono subset_union_left
  have t := onNaturals h z
  rwa [edges,pairsEq,warpPairs i.injOn,warpPairs j.injOn,
    warpCard i.injOn,warpCard j.injOn,warpCard i.injOn,warpCard j.injOn] at t

theorem scale (f : feasible k e p) (t : ℕ) (pos : 1 ≤ t) :
    feasible k (t*e) (t*p) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases x : t = 0
    · simpa [x] using f
    rw [Nat.succ_mul,Nat.succ_mul]
    exact add (ih (by omega)) f

end
end BES.Templates
end
