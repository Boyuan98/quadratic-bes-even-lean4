module
public import RevisionSupport
public import RevisionFibres
@[expose] public section

/-! Two strict half-bounds give the choice δc=b+1. -/
namespace BES.Revision.Sampling
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}
variable {E L : ℕ → System} {I U J : Finset ℕ} {p a x c δ : ℝ}

structure Parameters (r k b N : ℕ) (δ c x a p : ℝ) : Prop where
  lN : 1 ≤ N
  room : r*k+2 ≤ N
  lp : p ≤ 1
  hp : 0 ≤ p
  hx : 0 < x
  lx : x < 1
  hc : 0 < c
  ha : 0 ≤ a
  coeff : δ*c = (b:ℝ)+1
  e : a*x^b = c*x
  pin : p*(N:ℝ)^r = a
  first : 2*(δ*budget (r+2) r k 1 a) < x*N
  second : 2*(δ*budget (r+2) r k 2 c)*x < 1

theorem selectParameters (u : 1 ≤ r) (h : 0 < δ) (k b : ℕ) :
    ∃ (N : ℕ) (c x a p : ℝ), Parameters r k b N δ c x a p := by
  let c := ((b:ℝ)+1)/δ
  have hc : 0 < c := by unfold c; positivity
  let z := δ*budget (r+2) r k 2 c
  have hz : 0 ≤ z := mul_nonneg h.le (budgetNonneg _ _ _ _ hc.le)
  let x := 1/(2*z+2)
  have hx : 0 < x := by unfold x; positivity
  have lx : x < 1 := (div_lt_iff₀ (by linarith : 0 < 2*z+2)).mpr (by linarith)
  let a := c*x/x^b
  have ha : 0 < a := by unfold a; positivity
  let y := 2*(δ*budget (r+2) r k 1 a)
  obtain ⟨N,l⟩ := exists_nat_gt (max (max (y/x) a) ((r*k+2:ℕ):ℝ))
  obtain ⟨w,v⟩ := max_lt_iff.mp l
  obtain ⟨d,f⟩ := max_lt_iff.mp w
  have n : r*k+2 < N := by exact_mod_cast v
  have np : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have m : a ≤ (N:ℝ)^r := f.le.trans (by simpa using pow_le_pow_right₀ np u)
  refine ⟨N,c,x,a,a/(N:ℝ)^r,by omega,by omega,?_,by positivity,hx,lx,hc,ha.le,?_,?_,?_,?_,?_⟩
  · exact (div_le_iff₀ (by positivity : 0 < (N:ℝ)^r)).mpr (by simpa using m)
  · unfold c; field_simp
  · exact div_mul_cancel₀ _ (by positivity)
  · exact div_mul_cancel₀ _ (by positivity)
  · rw [mul_comm x]
    exact (div_lt_iff₀ hx).mp d
  change 2*z*(1/(2*z+2)) < 1
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < 2*z+2)]
  linarith

lemma Parameters.gain (g : Parameters r k b N δ c x a p) (h : 0 < δ)
    {M H : ℕ} {cost : ℝ} (size : M = N^(r+2)) (area : H = b*N^2)
    (err : cost ≤ budget (r+2) r k 1 a*N + budget (r+2) r k 2 c*x^2*(N:ℝ)^2) :
    (H:ℝ)*x + δ*cost < δ*(M*(p*x^b)) := by
  have np : 0 < (N:ℝ) := by exact_mod_cast g.lN
  have hx := g.hx
  have e2 := mul_le_mul_of_nonneg_left err h.le
  have e3 := mul_lt_mul_of_pos_right g.first np
  have e4 := mul_lt_mul_of_pos_right g.second (show 0 < x*(N:ℝ)^2 by positivity)
  have eg : δ*(M*(p*x^b)) = ((b:ℝ)+1)*x*(N:ℝ)^2 := by
    rw [size,Nat.cast_pow,pow_add,← g.coeff,mul_assoc δ c x,← g.e,← g.pin]
    ring
  rw [eg,area,Nat.cast_mul,Nat.cast_pow]
  linarith only [e2,e3,e4]

lemma profitableOutcome {W : System} (t : Transversals I U E L N (r+2) b)
    (g : Parameters r k b N δ c x a p) (h : 0 < δ)
    (area : W.card = b*N^2) (sub : ∀ i ∈ I, unpaid E L i ⊆ W) :
    ∃ M ⊆ I, ((M.biUnion (unpaid E L)).card:ℝ) + δ*(failures k E L M).card < δ*M.card := by
  have room : r*k+2 ≤ U.card := by
    rw [t.room]
    exact g.room.trans (by rw [add_mul];omega)
  have cost := allSizes t g.lN room g.hx g.lx.le g.hc g.ha g.e g.pin
  have dsub : ∀ J ∈ failures k E L I, J ⊆ I := fun _ m => mem_powerset.mp (mem_filter.mp m).1
  obtain ⟨M,m,w⟩ := pickSaving sub t.debts dsub g.hx.le g.lx.le g.hp g.lp
    (g.gain h t.size area cost)
  have e : failures k E L M = (failures k E L I).filter (· ⊆ M) := by
    ext S
    simp only [failures,mem_filter,mem_powerset]
    exact ⟨fun ⟨j,y⟩ => ⟨⟨j.trans m,y⟩,j⟩,fun ⟨⟨_,y⟩,j⟩ => ⟨j,y⟩⟩
  exact ⟨M,m,by rwa [e]⟩

theorem sharpCopies (v : Valid k d β F P) (h : 0 < δ) :
    ∃ (I : Finset ℕ) (E L : ℕ → System),
    (∀ i ∈ I, Valid k d β (E i) (L i)) ∧ (∀ i ∈ I, (E i).card = F.card) ∧
    (∀ i ∈ I, (L i).card = P.card) ∧
    ((I.biUnion (unpaid E L)).card:ℝ) + δ*(failures k E L I).card < δ*I.card ∧
    (Adm k F → ∀ i ∈ I, Adm k (E i)) := by
  obtain ⟨e,u⟩ := v.ne
  have s : 3 ≤ (V F).card := (v.triple _ u).ge.trans (card_le_card (Block.edgeV u))
  let r := (V F).card - 2
  have l : 1 ≤ r := by unfold r;omega
  have y : (V F).card = r+2 := by unfold r;omega
  obtain ⟨N,c,x,a,p,g⟩ := selectParameters l h k ((V F).powersetCard 2 \ P).card
  obtain ⟨M,W,C,R,U,t,area,sub,z,j,f,H⟩ := exactTransversals v g.lN
  rw [y] at t
  obtain ⟨K,m,w⟩ := profitableOutcome t g h area sub
  exact ⟨K,C,R,fun i q => z i (m q),fun i q => j i (m q),fun i q => f i (m q),w,
    fun A i q => H A i (m q)⟩

theorem sharpProfitable (k d : ℕ) : Profitable k d := by
  intro β _ F P v δ h
  obtain ⟨I,E,L,u,x,y,z,_⟩ := sharpCopies v h
  exact ⟨I,E,L,u,x,y,z⟩

end
end BES.Revision.Sampling
end
