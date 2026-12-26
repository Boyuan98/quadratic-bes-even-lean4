module
public import SixRow
@[expose] public section
namespace BES.Six
open Finset Block Chains Reserve TypeA TypeB Incidence Growth GlobalCount Charge LinkCount
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}
variable {C I L : Finset (Fam α)} {M P U Z H E : Fam α}
open External
variable {m n i j r d : ℕ} {b : Pack α} {D₁ D₂ : Finset (Pack α)}

lemma table (a : Adm (6*m) H) (h : Best m H b) (two : b.a = 2)
    {f g : Finset α → Fam α} (z : P.card = 6) (kind : r=5 ∨ r=7)
    (v : ∀ p ∈ P, OnPair b.B (H \ b.B) p (f p) ∧ (f p).card = 4 ∧ f p ⊆ g p ∧
        OnPair b.B (H \ b.B) p (g p) ∧ (g p).card = r) : False := by
  have o := outsideMax a h
  have l := h.size
  have x := h.exc
  have c := h.card
  obtain ⟨P₂,s₂,e₂⟩ := exists_subset_card_eq (by omega : 2 ≤ P.card)
  obtain ⟨P₃,u₃,s₃,e₃⟩ := exists_subsuperset_card_eq s₂ (by omega : P₂.card ≤ 3) (by omega)
  obtain ⟨P₄,u₄,s₄,e₄⟩ := exists_subsuperset_card_eq s₃ (by omega : P₃.card ≤ 4) (by omega)
  obtain ⟨P₅,u₅,s₅,e₅⟩ := exists_subsuperset_card_eq s₄ (by omega : P₄.card ≤ 5) (by omega)
  have rows : ∃ A D E : Fam α, A ⊆ P ∧ P₃ ⊆ A ∧ D ⊆ P ∧ P₃ ⊆ D ∧ E ⊆ P ∧ P₂ ⊆ E ∧
      (A.card-P₂.card)*4 + P₂.card*r = 18 ∧ (P.card-E.card)*4 + E.card*r = 30 ∧
      ∃ Q ⊆ D, Q ⊆ E ∧ (D.card-Q.card)*4 + Q.card*r = 24 := by
    rcases kind with rfl|rfl
    · exact ⟨P₄,P₅,P,s₄,u₄,s₅,u₄.trans u₅,Subset.rfl,s₂,by omega,by omega,
        P₄,u₅,s₄,by omega⟩
    exact ⟨P₃,P,P₂,s₃,Subset.rfl,Subset.rfl,s₃,s₂,Subset.rfl,by omega,by omega,
      ∅,empty_subset _,empty_subset _,by simp [z]⟩
  obtain ⟨A,D,E,as',ia,ds,id',es,ie,ca,ce,Q,qd,qe,cq⟩ := rows
  obtain ⟨_,t4,c4,l4⟩ := assemble o (empty_subset P₃) (fun p m => v p (s₃ m))
    (by simp [e₃] : (P₃.card-(∅ : Fam α).card)*4+(∅ : Fam α).card*r=12) (by omega)
  obtain ⟨_,t5,c5,l5⟩ := assemble o (u₃.trans ia) (fun p m => v p (as' m)) ca (by omega)
  obtain ⟨_,t6,c6,l6⟩ := assemble o qd (fun p m => v p (ds m)) cq (by omega)
  obtain ⟨s7,t7,c7,l7⟩ := assemble o es v ce (by omega)
  have ladder : Ladder H (row b.B f g P E) 7 := by
    refine ⟨s7,by decide,t7,by omega,?_⟩
    intro i lo up
    refine ⟨row b.B f g P₃ ∅,rowMono s₃ (empty_subset _),t4,.inr ⟨by omega,up,by omega⟩,?_⟩
    intro j y w
    rcases (show j=4 ∨ j=5 ∨ j=6 ∨ j=7 by omega) with rfl|rfl|rfl|rfl
    · exact ⟨_,rowMono s₃ (empty_subset _),t4,by omega,Subset.rfl⟩
    · exact ⟨_,rowMono as' ie,t5,by omega,rowMono ia (empty_subset _)⟩
    · exact ⟨_,rowMono ds qe,t6,by omega,rowMono id' (empty_subset _)⟩
    exact ⟨_,Subset.rfl,t7,by omega,rowMono s₃ (empty_subset _)⟩
  have := h.max 7 (by omega) _ ladder (by omega)
  omega

theorem ten (a : Adm (6*m) H) (h : Best m H b) (two : b.a = 2)
    (s : G ⊆ H \ b.B) (inc : M ⊆ allP b.B) (marks : ∀ p ∈ M, Nested G p) : M.card ≤ 10 := by
  by_contra! bad
  have choices : ∀ p ∈ M, ∃ F A, OnPair b.B (H \ b.B) p F ∧ F.card = 4 ∧ F ⊆ A ∧
      OnPair b.B (H \ b.B) p A ∧ (A.card = 5 ∨ A.card = 7) := by
    intro p t
    obtain ⟨_,F,A,u,v,w,z,c,y,pc,i⟩ := marks p t
    have j := (mem_powersetCard.mp (inc t)).1
    exact ⟨F,A,⟨pc,j,u.trans (v.trans s),w,i⟩,c,u,⟨pc,j,v.trans s,z,i.trans (monoV u)⟩,y⟩
  choose! f g data using choices
  have many : ∃ r, (r=5 ∨ r=7) ∧ 6 ≤ (M.filter (fun p => (g p).card = r)).card := by
    have v := card_filter_add_card_filter_not (s:=M) (fun p => (g p).card = 5)
    by_cases big : 6 ≤ (M.filter (fun p => (g p).card = 5)).card
    · exact ⟨5,.inl rfl,big⟩
    have u : M.filter (fun p => ¬ (g p).card = 5) ⊆ M.filter (fun p => (g p).card = 7) := by
      intro p t
      obtain ⟨l,o⟩ := mem_filter.mp t
      exact mem_filter.mpr ⟨l,(data p l).2.2.2.2.resolve_left o⟩
    exact ⟨7,.inr rfl,(show 6 ≤ (M.filter (fun p => ¬ (g p).card = 5)).card by omega).trans
      (card_le_card u)⟩
  obtain ⟨r,kd,l⟩ := many
  obtain ⟨P,u,c⟩ := exists_subset_card_eq l
  apply table a h two (f:=f) (g:=g) c kd
  intro p t
  obtain ⟨y,w⟩ := mem_filter.mp (u t)
  obtain ⟨i,j,z,b,_⟩ := data p y
  exact ⟨i,j,z,b,w⟩
#print axioms ten
end BES.Six
end
