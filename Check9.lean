import Paper
open BES Finset Filter Topology
open scoped Classical
variable {α : Type} [DecidableEq α] {d m : ℕ} {c r l : ℝ}

-- The raw form of (5) and (6). In particular, the same w is tested
-- for all ambient extensions H and all intermediate remainders R.
theorem check91 (hd : 2 ≤ d) (hm : 1 ≤ m) (hc : 0 < c) (hr : 0 ≤ r) (u : r < 1)
    (hl : 0 ≤ l)
    (five : ∀ a : ℕ, 1 ≤ a →
      c * (d*a:ℕ) ≤ (1-r) *
        (((Nat.choose (d*((a+1)/2)+2) 2 + (if a=2 then 2*d else 0) : ℕ) : ℝ) - l) - 1)
    (input : ∀ G : Fam α, Nine.Residual d m G → ∃ w : Finset α → ℝ,
      (∀ p, 0 ≤ w p ∧ w p ≤ 1) ∧ (∀ p, w p ≠ 0 → p ∈ pairs G (d*m)) ∧
      c * G.card ≤ ∑ p ∈ pairs G (d*m), w p ∧
      ∀ H R B : Fam α, Adm (d*m) H → G ⊆ R → R ⊆ H → B ⊆ H → Tight B → Disjoint B R →
        ∀ a : ℕ, 1 ≤ a → a < m → B.card = d*a →
        (∀ T ⊆ R, T.card = d → d < (V T \ V B).card) →
        ((((V B).powersetCard 2).filter (fun p => r < w p ∨ p ∈ Block.shadow R)).card:ℝ) ≤ l)
    (H : Fam α) (a : Adm (d*m) H) :
    c * H.card ≤ ((pairs H (d*m)).card:ℝ) := by
  refine Nine.theorem91 (r:=r) (l:=l) ⟨hd,hm,hc,hr,u,hl,five⟩ ?_ a
  intro G g
  obtain ⟨w,x,y,z,h⟩ := input G g
  exact ⟨w,⟨x,y,z⟩,fun H R B s o n p q e =>
    h H R B o.adm s o.rest o.block o.tight o.sep n p q e o.excluded⟩

theorem checkPi91 (v : Nine.Params d m c r l) (h : Nine.Input ℕ d m c r l) :
    piBES (d*m) ≤ 1/(2*c) := pi91 v h

theorem check93 (hm : 1 ≤ m) :
    piBES (6*m) ≤ piBES 6 ∧ piBES 6 = 61/330 ∧ (61:ℝ)/330 < 3/16 :=
  BES.theorem93 hm

theorem check94 (hm : 2 ≤ m) (hc : 0 < c) (hc' : c ≤ 3)
    (h : Nine.LightInput ℕ m c) : piBES (12*m) ≤ 1/(2*c) := pi94 hm hc hc' h

theorem checkAssembly9 (hm : 2 ≤ m) :
    Assembly.ResidualUpper (12*m) := Nine.residualOfLight hm (Nine.remaining hm)

#print BES.Nine.Chain
#print BES.Nine.Special
#print BES.Nine.Residual
#print BES.Nine.Params
#print BES.Nine.Five
#print BES.Nine.Input
#print BES.Nine.Weights
#print BES.Nine.Local
#print BES.External.Outside
#print BES.Nine.bad
#print BES.Nine.LightInput
#print BES.Nine.Thin
#print BES.Nine.Remaining
#check @check91
#print axioms check91
#print axioms checkPi91
#print axioms check93
#print axioms check94
#print axioms checkAssembly9
