import NineBridge
open Finset BES BES.Nine BES.Assembly
open scoped Classical

variable {α : Type} [DecidableEq α] {m : ℕ} {G : Fam α}

def noNested (G : Fam α) (m : ℕ) : Prop :=
  ∀ a, 1 ≤ a → a < m → ∀ B ⊆ G, ∀ X, ¬ Chain 12 a B X

theorem check101 (hm : 2 ≤ m) (a : Adm (12*m) G) (ord : noNested G m)
    (ban : ∀ S ⊆ G, Tight S → S.card ≠ 4 ∧ S.card ≠ 6) :
    ∃ w : Finset α → ℝ, (∀ p, 0 ≤ w p ∧ w p ≤ 1) ∧
      (∀ p, w p ≠ 0 → ∃ j ≤ 6*m, Witness G p j) ∧
      (3-1/(2*(BES.D (12*m):ℝ)+1))*G.card ≤ ∑ p ∈ pairs G (6*m), w p := by
  obtain ⟨w,b⟩ := Ten.lemma101 hm ⟨a,ord⟩ ban
  exact ⟨w,b.val,fun p v => LinkCount.memPairs.mp (b.supp p v),b.mass⟩

theorem check111 (hm : 2 ≤ m) (a : Adm (12*m) G) (ord : noNested G m)
    (sp : ∀ B ⊆ G, ∀ X ⊆ B, Tight B → B.card = 24 → Tight X → X.card ≠ 18) :
    ∃ w : Finset α → ℝ, (∀ p, 0 ≤ w p ∧ w p ≤ 1) ∧
      (∀ p, w p ≠ 0 → ∃ j ≤ 6*m, Witness G p j) ∧
      (3-1/(2*(BES.D (12*m):ℝ)+1))*G.card ≤ (∑ p ∈ pairs G (6*m), w p) ∧
      (∀ p, ¬ Witness G p 1 → ¬ Witness G p 2 → ¬ Witness G p 3 →
        ¬ Witness G p 4 → ¬ Witness G p 6 → w p ≤ 1/5) := by
  have r : Residual 12 m G :=
    ⟨Ten.smallAdm ⟨a,ord⟩ hm,a,ord,fun _ _ => sp⟩
  obtain ⟨w,b,t,s⟩ := Ten.lemma111 hm r
  refine ⟨w,b.val,fun p v => LinkCount.memPairs.mp (s p v),?_,t⟩
  have sub : pairs G (6*m) ⊆ pairs G (12*m) := by
    intro p u
    obtain ⟨j,l,v⟩ := LinkCount.memPairs.mp u
    exact LinkCount.memPairs.mpr ⟨j,by omega,v⟩
  rw [sum_subset sub (fun p _ n => by by_contra e;exact n (s p e))]
  exact b.mass

theorem checkRemaining (m : ℕ) (hm : 2 ≤ m) : Remaining m := remaining hm

theorem checkUpper (m : ℕ) (hm : 2 ≤ m) (G : Fam α) (a : Adm (12*m) G) :
    rate (12*m)*G.card ≤ ((pairs G (12*m)).card:ℝ) :=
  finite94 hm (rateBounds _).1 (rateBounds _).2 (Ten.light hm) a

#print BES.Nine.Chain
#print BES.Nine.Residual
#print BES.Nine.Remaining
#print BES.Ten.Ordinary
#print BES.Assembly.Inputs
#check @check101
#check @check111
#check @checkRemaining
#check @checkUpper
#print axioms check101
#print axioms check111
#print axioms checkRemaining
#print axioms checkUpper
#print axioms BES.Ten.lemma101
#print axioms BES.Ten.lemma111
#print axioms BES.Nine.remaining
#print axioms BES.Assembly.residual
#print axioms BES.Assembly.conditional
