module
public import PackReduction
public import PaperCount
public import NineBridge
@[expose] public section
namespace BES
open Finset Filter Topology Seeds Construct
open scoped Classical
noncomputable section
variable {k n m d β : ℕ}

/-- π(k) is identified with the limit of the original extremum in theorem21. -/
def piBES (k : ℕ) : ℝ := limitValue k

theorem theorem21 (hk : 2 ≤ k) :
    Tendsto (density k) atTop (𝓝 (piBES k)) ∧
    piBES k = limsup (admDensity k) atTop ∧
    Tendsto (admDensity k) atTop (𝓝 (piBES k)) :=
  ⟨(limitBoth hk).1,rfl,(limitBoth hk).2⟩

theorem theorem22 (hk : 2 ≤ k) {F : System} (a : Adm k F) (t : F.Nonempty) :
    (F.card:ℝ)/(2*((pairs F (k/2)).card:ℝ)) ≤ piBES k := packing hk F a t

theorem theorem31 (hk : 4 ≤ k) :
    (¬ 3 ∣ k → 3/16 ≤ piBES k) ∧ (¬ 4 ∣ k → 2/11 ≤ piBES k) :=
  ⟨fun nd => lower3 hk nd (packing (by omega)) (lemma32 (by omega) 3),
   fun nd => lower4 hk nd (packing (by omega)) (lemma32 (by omega) 4)⟩

lemma paidRatio {G L : System} (hk : 2 ≤ k) (a : Adm k G) (ne : G.Nonempty)
    (sub : pairs G (k/2) ⊆ L) :
    (G.card:ℝ)/(2*(L.card:ℝ)) ≤ piBES k := by
  have l : ((pairs G (k/2)).card:ℝ) ≤ L.card := by exact_mod_cast card_le_card sub
  have p : 0 < ((pairs G (k/2)).card:ℝ) := by exact_mod_cast nonemptyPairs hk a ne
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith)
    (by linarith)).trans (theorem22 hk a ne)

def depth (k : ℕ) := (k-2)/4 + 1

theorem exact41 (h : 4 ≤ k) (e : Even k) :
    1/6 + 1/(36*(Rec.cumulative (depth k):ℝ)+12) ≤ piBES k := by
  have z : k ≤ 4*depth k := by unfold depth;obtain ⟨i,t⟩ := e;omega
  obtain ⟨a,p,q,s⟩ := construct h e z
  have r := paidRatio (by omega) a (card_pos.mp (by omega)) s
  rw [p,q] at r
  push_cast at r
  have v := gain (Rec.cumulative (depth k))
  rw [show (2:ℝ)*(6*Rec.cumulative (depth k)+2) = 12*Rec.cumulative (depth k)+4 by ring] at r
  linarith

theorem theorem41 (h : 4 ≤ k) (e : Even k) :
    1/6 + 1/(36*(Rec.Nr (depth k):ℝ)+12) ≤ piBES k := by
  have l : (Rec.cumulative (depth k):ℝ) ≤ (Rec.Nr (depth k):ℝ) := by
    exact_mod_cast Rec.coarseCount (depth k)
  apply le_trans _ (exact41 h e)
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))

theorem theorem62 (h : 2 ≤ m) : piBES (6*m) ≤ 2/11 :=
  Six.upper62 (by omega) (by omega)

theorem pi91 {c r l : ℝ} (h : Nine.Params d m c r l) (w : Nine.Input ℕ d m c r l) :
    piBES (d*m) ≤ 1/(2*c) := by
  have hk : 2 ≤ d*m := by
    have hd := h.hd
    have hm := h.hm
    nlinarith
  obtain ⟨x,t,y⟩ := Nine.limit91 h w (reduction hk)
  rw [tendsto_nhds_unique (theorem21 hk).1 t]
  exact y

theorem pi94 {c : ℝ} (hm : 2 ≤ m) (p : 0 < c) (hc : c ≤ 3)
    (h : Nine.LightInput ℕ m c) : piBES (12*m) ≤ 1/(2*c) :=
  pi91 (Nine.params94 (by omega) p hc) (Nine.input94 h)

end
end BES
end
