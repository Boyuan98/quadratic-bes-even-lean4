module
public import PaperMain
@[expose] public section
namespace BES
open Finset Filter Topology Seeds Construct
open scoped Classical
noncomputable section
variable {k n m d β : ℕ}

theorem sumD (k : ℕ) :
    D k = ∑ j ∈ range (k/4), Rec.f (j+1) 1 := by
  change Rec.cumulative (k/4) = _
  generalize k/4 = r
  induction r with
  | zero => simp [Rec.cumulative,column]
  | succ r h => rw [Rec.step,h,sum_range_succ]

theorem strictTwelve {a b : ℕ} (l : 1 ≤ a) (t : a < b) : piBES (12*b) < piBES (12*a) := by
  rw [value11 _ (by omega) ⟨6*b,by omega⟩,value11 _ (by omega) ⟨6*a,by omega⟩]
  exact Rec.decreasing t

set_option maxHeartbeats 10000000 in
theorem tableD : D 12 = 15 ∧ D 24 = 41715 ∧ D 36 = 1378151859 ∧
    D 48 = 186535104413523 := by decide +kernel

theorem tablePi :
    piBES 12 = 31/184 ∧ piBES 24 = 83431/500584 ∧
    piBES 36 = 2756303719/16537822312 ∧ piBES 48 = 373070208827047/2238421252962280 := by
  obtain ⟨a,b,c,d⟩ := tableD
  rw [value11 12 (by decide) (by decide),value11 24 (by decide) (by decide),
    value11 36 (by decide) (by decide),value11 48 (by decide) (by decide)]
  norm_num [answer,a,b,c,d]

/-- The original maximum, written out as a finite maximization over triple systems.
    The distinct triples are the members of a k-element subfamily. -/
def paperMax (n k : ℕ) :=
  (((univ : Finset (Fin n)).powerset.powerset).filter fun G =>
    (∀ e ∈ G, e.card = 3) ∧
    ∀ S ⊆ G, S.card = k → k+3 ≤ (S.biUnion (fun e => e)).card).sup card

theorem paperMax_eq (n k : ℕ) : paperMax n k = extremum n (Avoid k) := by
  have h : (fun G : Fam (Fin n) => (∀ e ∈ G, e.card = 3) ∧
      ∀ S ⊆ G, S.card = k → k+3 ≤ (S.biUnion (fun e => e)).card) = Avoid k := by
    funext G
    apply propext
    constructor
    · exact fun ⟨t,s⟩ => ⟨t,fun S m e => by rw [e];exact s _ m e⟩
    exact fun ⟨t,s⟩ => ⟨t,fun S m e => by have y := s _ m e;rw [e] at y;exact y⟩
  unfold paperMax extremum systems
  simp only [h]

theorem theorem11Raw (k : ℕ) (hk : 8 ≤ k) (e : Even k) :
    Tendsto (fun n : ℕ => (paperMax n k:ℝ)/(n:ℝ)^2) atTop
      (𝓝 (if ¬ 3 ∣ k then 3/16 else if k % 12 = 6 then 2/11
        else let z := ∑ j ∈ range (k/4), Rec.f (j+1) 1
             (2*(z:ℝ)+1)/(12*(z:ℝ)+4))) := by
  simp only [paperMax_eq,← sumD]
  exact theorem11Explicit k hk e

#print axioms tableD
#print axioms tablePi
#print axioms theorem11Raw

end
end BES
end
