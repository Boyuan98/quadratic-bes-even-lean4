module
public import PackBound
@[expose] public section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

open Filter Topology

variable {α : Type} [DecidableEq α] {H : Fam α}

lemma codeSystem (a : Adm k H) :
    ∃ F : System, Adm k F ∧ F.card = H.card ∧ (V F).card = (V H).card := by
  let f : α → ℕ := fun x => if h : x ∈ V H then (Fintype.equivFin (V H) ⟨x,h⟩).val else 0
  have u : Set.InjOn f (V H) := by
    intro x hx y hy e
    have u : x ∈ V H := hx
    have v : y ∈ V H := hy
    unfold f at e
    rw [dite_eq_left u,dite_eq_left v] at e
    exact congrArg Subtype.val ((Fintype.equivFin (V H)).injective (Fin.ext e))
  exact ⟨warp f H,warpAdm u a,warpCard u,by rw [warpV,card_image_of_injOn u]⟩

lemma pairSquare (F : System) (m : ℕ) (l : (V F).card ≤ n) :
    2*((pairs F m).card:ℝ) ≤ (n:ℝ)^2 := by
  exact_mod_cast (Nat.mul_le_mul_left 2 ((pcount F m).trans (Nat.choose_le_choose _ l))).trans
    (twiceChoose n)

lemma finiteAdm (hk : 2 ≤ k) (a : Adm k H) :
    (H.card:ℝ) ≤ limitValue k * (V H).card^2 := by
  have z : 0 ≤ limitValue k := by linarith [limitFloor hk]
  obtain ⟨F,b,c,s⟩ := codeSystem a
  rw [← c,← s]
  rcases F.eq_empty_or_nonempty with rfl|t
  · rw [card_empty,Nat.cast_zero]
    positivity
  have p : 0 < ((pairs F (k/2)).card:ℝ) := by exact_mod_cast nonemptyPairs hk b t
  have r := (div_le_iff₀ (by positivity : (0:ℝ) < 2*(pairs F (k/2)).card)).mp
    (packing hk F b t)
  exact r.trans (mul_le_mul_of_nonneg_left (pairSquare F (k/2) le_rfl) z)

lemma denseAny (hk : 2 ≤ k) (n : ℕ) : Dense k (admDensity k n) := by
  intro c l
  by_cases y : c < 0
  · exact Eventually.of_forall (fun _ => y.trans_le (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
  have t := (not_lt.mp y).trans_lt l
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    have e := h.antisymm (Nat.cast_nonneg n)
    simp [admDensity,e] at t
  obtain ⟨H,a,e,_⟩ := attains (admNil (α:=Fin n) k)
  obtain ⟨F,b,c',s⟩ := codeSystem a
  have w := card_le_card (subset_univ (V H))
  rw [card_univ,Fintype.card_fin] at w
  rw [admDensity,← e,← c'] at t l
  have ne : F.Nonempty := by
    by_contra! h
    simp [h] at t
  have p : 0 < ((pairs F (k/2)).card:ℝ) := by exact_mod_cast nonemptyPairs hk b ne
  exact packAdmissible hk b ne _ (l.trans_le
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pairSquare _ _ (s.le.trans w))))

lemma denseValue (hk : 2 ≤ k) : Dense k (limitValue k) := by
  intro c l
  by_contra neg
  have h : ∀ n, admDensity k n ≤ c := by
    intro n
    exact le_of_not_gt fun t => neg (denseAny hk n c t)
  apply l.not_ge
  apply limsup_le_of_le _ (Eventually.of_forall h)
  exact isCoboundedUnder_le_of_le _ (x:=(0:ℝ)) fun _ =>
    div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

end
end BES.Construct
end
