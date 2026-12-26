module
public import LiftScale
@[expose] public section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}
variable {E L : ℕ → System} {I U J : Finset ℕ} {p a x c δ : ℝ}

lemma Transversals.saving (t : Transversals I U E L N (r+2) b)
    (g : Scale r k b N δ c x a p) (h : 0 < δ) :
    ∃ M ⊆ I, ((M.biUnion (unpaid E L)).card:ℝ) + δ*(failures k E L M).card < δ*M.card := by
  have room : r*k+2 ≤ U.card := by
    rw [t.room]
    exact g.room.trans (by rw [add_mul];omega)
  have cost := t.total g.lN room g.hx g.lx g.hc g.ha g.e g.pin
  have area : (U.powersetCard 2).card ≤ ((r+2)*N)^2 := by
    rw [card_powersetCard,t.room]
    exact Nat.choose_le_pow _ _
  have sub : ∀ i ∈ I, unpaid E L i ⊆ U.powersetCard 2 := by
    intro i m e v
    obtain ⟨w,l⟩ := mem_powersetCard.mp (mem_sdiff.mp v).1
    exact mem_powersetCard.mpr ⟨w.trans (t.sub _ m),l⟩
  have dsub : ∀ J ∈ failures k E L I, J ⊆ I := fun _ m => mem_powerset.mp (mem_filter.mp m).1
  obtain ⟨M,m,w⟩ := pickSaving sub t.debts dsub g.hx.le g.lx g.hp g.lp
    (g.gain h t.size area cost)
  have e : failures k E L M = (failures k E L I).filter (· ⊆ M) := by
    ext S
    simp only [failures,mem_filter,mem_powerset]
    exact ⟨fun ⟨j,y⟩ => ⟨⟨j.trans m,y⟩,j⟩,fun ⟨⟨_,y⟩,j⟩ => ⟨j,y⟩⟩
  exact ⟨M,m,by rwa [e]⟩

theorem profitableCopies (v : Valid k d β F P) (h : 0 < δ) :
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
  obtain ⟨N,c,x,a,p,g⟩ := chooseScale l h k ((V F).powersetCard 2 \ P).card
  obtain ⟨M,W,C,R,t,z,j,f,H⟩ := transversals v g.lN
  rw [y] at t
  obtain ⟨K,m,w⟩ := t.saving g h
  exact ⟨K,C,R,fun i q => z i (m q),fun i q => j i (m q),fun i q => f i (m q),w,
    fun A i q => H A i (m q)⟩

theorem profitable (k d : ℕ) : Profitable k d := by
  intro β _ F P v δ h
  obtain ⟨I,E,L,u,x,y,z,_⟩ := profitableCopies v h
  exact ⟨I,E,L,u,x,y,z⟩

theorem lemma32 (hk : 2 ≤ k) (d : ℕ) : Lift k d :=
  lifting hk (sampleByDeletion (profitable k d))

theorem viaPacking (pack : ∀ k, 8 ≤ k → Even k → PackAll k) : Theorem11 :=
  viaSampling pack (fun k _ _ d _ _ => sampleByDeletion (profitable k d))

#print axioms profitable
#print axioms lemma32
#print axioms viaPacking

end
end BES.Construct
end
