module
public import NineChecks
@[expose] public section
namespace BES.Nine
open Finset Block Incidence Six LinkCount External
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q : Finset α}
variable {d m i j k n : ℕ} {b u : Pack α} {I E : Finset (Pack α)}
variable {c r l : ℝ}

open Filter Topology
lemma shWitness (a : Triple G) (x : p ∈ shadow G) : Witness G p 1 := by
  obtain ⟨pc,e,h,v⟩ := sh.mp x
  exact ⟨pc,{e},singleton_subset_iff.mpr h,singleT (a _ h),card_singleton _,by rwa [singleV]⟩

def indicator (G : Fam α) (p : Finset α) : ℝ := if p ∈ pairs G 3 then 1 else 0

lemma local93 (G : Fam α) : Local 6 m G 0 5 (indicator G) := by
  intro H R B s o n _ _ _
  have inc : bad B R (indicator G) 0 ⊆ pairs R 3 := by
    intro p u
    rcases (mem_filter.mp u).2 with v|v
    · apply monoPairs s (le_refl 3)
      by_contra y
      simp [indicator,y] at v
    exact memPairs.mpr ⟨1,by decide,shWitness (tripleSub o.adm o.rest) v⟩
  have y := boundShort o (.inl rfl) (filter_subset _ _) inc
  exact_mod_cast (show (bad B R (indicator G) 0).card ≤ 5 from Nat.le_of_lt_succ y)

lemma input93 (hm : 1 ≤ m) (pk : Packing 6) (six : limsup (admDensity 6) atTop = 61/330) :
    Input ℕ 6 m (165/61) 0 5 := by
  intro G h
  have inc : pairs G 3 ⊆ pairs G (6*m) := monoPairs Subset.rfl (by omega)
  refine ⟨indicator G,⟨?_,?_,?_⟩,local93 G⟩
  · intro p;unfold indicator;split <;> norm_num
  · intro p y
    apply inc
    by_contra n
    simp [indicator,n] at y
  have eq : (pairs G (6*m)).filter (· ∈ pairs G 3) = pairs G 3 := by
    ext p; exact mem_filter.trans ⟨And.right,fun g => ⟨inc g,g⟩⟩
  unfold indicator
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one]
  rcases G.eq_empty_or_nonempty with e|ne
  · rw [e,card_empty];simp
  have y := pk G h.small ne
  have z : (0:ℝ) < (pairs G 3).card := by
    exact_mod_cast Seeds.nonemptyPairs (by decide) h.small ne
  change (G.card:ℝ)/(2*(pairs G 3).card) ≤ limsup (admDensity 6) atTop at y
  rw [six,div_le_iff₀ (by linarith : (0:ℝ) < 2*(pairs G 3).card)] at y
  linarith

-- PaperSmall.lean supplies both inputs, including the proof at six.
theorem theorem93 (hm : 1 ≤ m) (red : Reduction (6*m)) (r6 : Reduction 6)
    (pk : Packing 6) (known : Tendsto (density 6) atTop (𝓝 (61/330))) :
    ∃ π : ℝ, Tendsto (density (6*m)) atTop (𝓝 π) ∧ π ≤ 61/330 ∧ (61:ℝ)/330 < 3/16 := by
  have e := tendsto_nhds_unique (show Tendsto (density 6) atTop (𝓝 (limsup (admDensity 6) atTop)) from r6) known
  obtain ⟨π,h,l⟩ := limit91 (params93 hm) (input93 hm pk e) red
  exact ⟨π,h,by linarith,by norm_num⟩

def Thin (G : Fam α) (w : Finset α → ℝ) := ∀ p, ¬ Witness G p 1 → ¬ Witness G p 2 →
    ¬ Witness G p 3 → ¬ Witness G p 4 → ¬ Witness G p 6 → w p ≤ 1/5
def LightInput (α : Type) [DecidableEq α] (m : ℕ) (c : ℝ) :=
  ∀ G : Fam α, Residual 12 m G → ∃ w, Weights (12*m) G c w ∧ Thin G w

lemma liftWitness (s : G ⊆ R) (y : Witness G p j) : Witness R p j := by
  obtain ⟨pc,T,h,t,e,v⟩ := y
  exact ⟨pc,T,h.trans s,t,e,v⟩

lemma local94 {w : Finset α → ℝ} (t : Thin G w) : Local 12 m G (1/5) 22 w := by
  intro H R B s o n _ _ _
  suffices (bad B R w (1/5)).card ≤ 22 by exact_mod_cast this
  apply External.local94 o
  intro p u
  refine ⟨(mem_powersetCard.mp (mem_filter.mp u).1).1,?_⟩
  rcases (mem_filter.mp u).2 with y|y
  · by_contra! z
    exact y.not_ge (t p (mt (liftWitness s) z.1) (mt (liftWitness s) z.2.1)
      (mt (liftWitness s) z.2.2.1) (mt (liftWitness s) z.2.2.2.1) (mt (liftWitness s) z.2.2.2.2))
  exact .inl (shWitness (tripleSub o.adm o.rest) y)

lemma input94 (h : LightInput α m c) : Input α 12 m c (1/5) 22 := by
  intro G g
  obtain ⟨w,u,t⟩ := h G g
  exact ⟨w,u,local94 t⟩

theorem finite94 (hm : 2 ≤ m) (p : 0 < c) (hc : c ≤ 3) (h : LightInput α m c)
    (a : Adm (12*m) H) : c*H.card ≤ ((pairs H (12*m)).card:ℝ) :=
  theorem91 (params94 (by omega) p hc) (input94 h) a

theorem lemma94 (hm : 2 ≤ m) (p : 0 < c) (hc : c ≤ 3) (h : LightInput ℕ m c)
    (red : Reduction (12*m)) :
    ∃ π : ℝ, Tendsto (density (12*m)) atTop (𝓝 π) ∧ π ≤ 1/(2*c) :=
  limit91 (params94 (by omega) p hc) (input94 h) red

end
end BES.Nine
end
