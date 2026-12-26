module
public import EightTotal
@[expose] public section
namespace BES.Eight
open Seven Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k : ℕ}

variable {I C E : Finset (Fam α)}

lemma witnessUp (s : L ⊆ G) (w : Witness L p i) : Witness G p i := by
  obtain ⟨c,T,h,t,n,m⟩ := w
  exact ⟨c,T,h.trans s,t,n,m⟩
lemma internal (f : Frame G M L C E) (h : inside C p ∨ inside E p) :
    Witness G p 4 ∨ Witness G p 6 := by
  rcases h with ⟨A,x,u⟩|⟨B,y,v⟩
  · exact .inl ((f.aa x).wit u)
  exact .inr ((f.six.block _ y).wit v)
lemma supported (f : Frame G M L C E) (p : Finset α) :
    finalW L C E p ≤ 31 ∧
    (finalW L C E p ≠ 0 → p ∈ pairs G 6) ∧
    (¬ Witness G p 1 → ¬ Witness G p 2 → ¬ Witness G p 3 → ¬ Witness G p 4 →
      ¬ Witness G p 6 → finalW L C E p ≤ 2) := by
  unfold finalW
  split
  next h =>
    exact ⟨le_rfl,fun _ => memPairs.mpr ((internal f h).elim (fun w => ⟨4,by decide,w⟩)
      (fun w => ⟨6,le_rfl,w⟩)),fun _ _ _ m n => ((internal f h).elim m n).elim⟩
  refine ⟨ceiling f.clean (fairPay C E),?_,?_⟩
  · intro m
    rw [memPairs]
    rcases Seven.support m with w|w|w|w|w
    · exact ⟨1,by decide,witnessUp f.ll w⟩
    · exact ⟨2,by decide,witnessUp f.ll w⟩
    · exact ⟨3,by decide,witnessUp f.ll w⟩
    · exact ⟨5,by decide,witnessUp f.ll w⟩
    exact ⟨1,by decide,witnessUp f.ll ((shOne f.clean.a).mp w)⟩
  intro n1 n2 n3 _ _
  have m : mid L (splitPay C E) p = 0 := by
    by_contra h
    obtain ⟨s,u⟩ := midSpec h
    exact n3 (witnessUp f.ll (s.wit (lock u)))
  have sh : p ∉ shadow L := fun z => n1 (witnessUp f.ll ((shOne f.clean.a).mp z))
  have nr' : p ∉ near L := fun z => (nr.mp z).elim (fun w => n1 (witnessUp f.ll w))
    (fun w => n2 (witnessUp f.ll w))
  simpa [Seven.score,m,light,sh,nr'] using (farBound (G:=L) (p:=p))

theorem decompose (a : Adm 12 G) : ∃ M L C E, Frame G M L C E := by
  obtain ⟨M,E,s⟩ := strip G 6
  obtain ⟨L,C,t⟩ := strip M 4
  exact ⟨M,L,C,E,a,s,t⟩

theorem precise81 (a : Adm 12 G) :
    ∃ w : Finset α → ℝ, (∀ p, 0 ≤ w p ∧ w p ≤ 1) ∧
      (∀ p, w p ≠ 0 → p ∈ pairs G 6) ∧
      (∀ p, ¬ Witness G p 1 → ¬ Witness G p 2 → ¬ Witness G p 3 → ¬ Witness G p 4 →
        ¬ Witness G p 6 → w p ≤ 2/31) ∧
      92*(G.card:ℝ)/31 ≤ ∑ p ∈ (V G).powersetCard 2, w p := by
  obtain ⟨M,L,C,E,f⟩ := decompose a
  refine ⟨fun p => (finalW L C E p:ℝ)/31,?_,?_,?_,?_⟩
  · intro p
    have k : (finalW L C E p:ℝ) ≤ 31 := by exact_mod_cast (supported f p).1
    exact ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num),(div_le_one (by norm_num : (0:ℝ)<31)).mpr k⟩
  · intro p n
    exact (supported f p).2.1 (fun z => n (by simp [z]))
  · intro p n m i j k
    apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 31)
    exact_mod_cast (supported f p).2.2 n m i j k
  · simp only [div_eq_mul_inv,← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ (31:ℝ)⁻¹)
    exact_mod_cast totalCost f

theorem theorem81 (a : Adm 12 G) : 92*G.card ≤ 31*(V G).card.choose 2 := by
  obtain ⟨M,L,C,E,f⟩ := decompose a
  apply (totalCost f).trans
  have h := sum_le_sum (s:=allP G) fun p _ => (supported f p).1
  rw [sum_const,smul_eq_mul,allP,card_powersetCard,mul_comm] at h
  exact h
theorem finite81 {n : ℕ} {H : Fam (Fin n)} (a : Adm 12 H) : 92*H.card ≤ 31*n.choose 2 := by
  have b := card_le_card (subset_univ (V H))
  rw [card_univ,Fintype.card_fin] at b
  exact (theorem81 a).trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ b))

end
end BES.Eight
end
