module
public import RevisionEighteen
@[expose] public section
/-!
The non-nested alternative of Section 6.1, the table of witnesses in
Section 6.2, and its use with the same restoration theorem as Section 9.
The row choices, counting lemmas and estimates adapt SixTable, SixArea
and SixLoss. The maximum here is over the families in the paper.
-/
namespace BES.Revision.SixCase
open Finset Block Incidence Six GlobalCount LinkCount External Nine Restore
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {H G M P J T X Y : Fam α}
  {b : Pack α} {m n r : ℕ} {p : Finset α}

lemma rootSize (h : Choice true 6 m H b) :
    b.X.card = 6*b.lo ∨ (4 ≤ b.lo ∧ b.lo ≤ 6 ∧ b.X.card = 24) := by
  rcases h.kind with (c|s)|⟨_,_,f⟩
  · exact .inl c.info.2.2.2.1
  · have := s.1;omega
  have hn := f.large
  obtain ⟨g,eq,_,t,_⟩ := f.seq
  have hp : 4 ≤ half b.a := by unfold half;omega
  have e := halfLe b.a
  rw [← eq,Restore.start]
  change _ = 6*half b.a ∨ (4 ≤ half b.a ∧ half b.a ≤ 6 ∧ _)
  split
  next lt => exact .inr ⟨hp,lt,(t 4 le_rfl (by omega)).2⟩
  exact .inl (t _ hp e).2

lemma regionEq (b : Pack α) : zone 6 b = region b := by
  have ns : ¬ Special 6 b.a b.B b.X := fun z => by have := z.1; omega
  rw [zone,spare,ite_eq_right ns,region]

lemma fortyPairs (a : Adm (6*m) H) (h : Choice true 6 m H b) (e : b.a=2) :
    40 ≤ (region b).card := by
  have ns : ¬ Special 6 b.a b.B b.X := fun z => by have := z.1; omega
  have x := h.toAvailable.tiny e.le ns
  have v : b.area.card = 28 := by
    rw [Pack.area,allP,card_powersetCard,h.toAvailable.tight.2,x]
    decide
  have y := manySpare a h.toAvailable e ns
  have sep : Disjoint b.area (spare 6 b) := by
    rw [spare,ite_eq_right ns,Six.extra,ite_eq_left e]; exact disjoint_sdiff_self_right
  rw [← regionEq,zone,card_union_of_disjoint sep]
  omega

lemma atLeast28 (h : Choice true 6 m H b) : 28 ≤ (region b).card := by
  have y := rootSize h
  have p := h.toAvailable.pos
  have le : 6 ≤ b.X.card := by unfold Pack.lo at y;omega
  apply le_trans _ (card_le_card (show b.area ⊆ region b from subset_union_left))
  rw [Pack.area,allP,card_powersetCard,h.toAvailable.tight.2]
  exact (by decide : 28 ≤ Nat.choose 8 2).trans (Nat.choose_le_choose _ (by omega))

lemma enoughPairs (h : Choice true 6 m H b) (e : b.a ≠ 2) : 66*b.a+9 ≤ 3*(region b).card := by
  have l := atLeast28 h
  by_cases sm : b.a ≤ 2
  · omega
  have u := card_le_card (show b.area ⊆ region b from subset_union_left)
  unfold Pack.area allP at u
  rw [card_powersetCard,h.toAvailable.tight.2] at u
  rcases rootSize h with z|⟨_,i,z⟩
  · have x : 2 ≤ b.lo := by unfold Pack.lo;omega
    have y : b.a ≤ 2*b.lo := by unfold Pack.lo;omega
    rw [z,Nat.choose_two_right] at u
    rw [show 6*b.lo+2-1=6*b.lo+1 by omega] at u
    have t : 132*b.lo+9 ≤ 3*((6*b.lo+2)*(6*b.lo+1)/2) := by
      have : 2*(132*b.lo+9) ≤ 3*((6*b.lo+2)*(6*b.lo+1)) := by
        nlinarith [Nat.mul_le_mul_right b.lo x]
      omega
    omega
  rw [z,show Nat.choose (24+2) 2 = 325 by decide] at u
  unfold Pack.lo at i
  omega

lemma layerTable (a : Adm (6*m) H) (h : Choice true 6 m H b) (ne : m ≠ 3) (two : b.a = 2)
    {f g : Finset α → Fam α} (z : P.card = 6) (kind : r=5 ∨ r=7)
    (v : ∀ p ∈ P, OnPair b.B (H \ b.B) p (f p) ∧ (f p).card = 4 ∧ f p ⊆ g p ∧
        OnPair b.B (H \ b.B) p (g p) ∧ (g p).card = r) : False := by
  have o := outside a h
  have l := h.size
  have c := h.toAvailable.card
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
  let R₄ := row b.B f g P₃ ∅
  let R₅ := row b.B f g A P₂
  let R₆ := row b.B f g D Q
  let R₇ := row b.B f g P E
  have i45 : R₄ ⊆ R₅ := rowMono ia (empty_subset _)
  have i46 : R₄ ⊆ R₆ := rowMono id' (empty_subset _)
  have i57 : R₅ ⊆ R₇ := rowMono as' ie
  have i67 : R₆ ⊆ R₇ := rowMono ds qe
  let rows := fun i : ℕ => if i = 4 then R₄ else if i = 5 then R₅ else if i = 6 then R₆ else R₇
  have fork : Fork 7 R₇ R₄ := by
    refine ⟨le_rfl,rows,rfl,rfl,?_,?_⟩
    · intro i lo hi
      rcases (show i=4 ∨ i=5 ∨ i=6 ∨ i=7 by omega) with rfl|rfl|rfl|rfl
      · exact ⟨t4,c4.trans (by omega)⟩
      · exact ⟨t5,c5.trans (by omega)⟩
      · exact ⟨t6,c6.trans (by omega)⟩
      exact ⟨t7,c7.trans (by omega)⟩
    intro i j lo mid hi exc
    unfold rows
    split_ifs <;> first | exact Subset.rfl | exact i45 | exact i46 | exact i57 | exact i67 | exact i45.trans i57 | omega
  have high : 7 < m := by omega
  have bad : 7 ≤ b.a := h.largest ⟨R₇,R₄,7⟩ ⟨s7,high,.inr ⟨rfl,rfl,fork⟩⟩
  omega

theorem tenPairs (a : Adm (6*m) H) (h : Choice true 6 m H b) (ne : m ≠ 3) (two : b.a = 2)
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
  apply layerTable a h ne two (f:=f) (g:=g) c kd
  intro p t
  obtain ⟨y,w⟩ := mem_filter.mp (u t)
  obtain ⟨i,j,z,b,_⟩ := data p y
  exact ⟨i,j,z,b,w⟩

theorem localLoss (a : Adm (6*m) H) (h : Choice true 6 m H b) (ne : m ≠ 3) (s : G ⊆ H \ b.B)
    (u : P ⊆ region b) (v : T ⊆ region b) (i : J ⊆ region b)
    (inc : P ⊆ T) (d : Disjoint P J)
    (ns : P ⊆ near (H \ b.B)) (tr : ∀ p ∈ T, p ∉ P → Witness (H \ b.B) p 3)
    (mk : ∀ p ∈ J, Nested G p) :
    66*b.a + 4 + (3*P.card + T.card + J.card) ≤ 4*(region b).card := by
  have o := outside a h
  have sub : region b ⊆ allP b.B := union_subset (allMono h.toAvailable.small) (extraShadow.trans shadowP)
  have tri : T ⊆ pairs (H \ b.B) 3 := by
    intro p y
    by_cases z : p ∈ P
    · exact near3 (ns z)
    exact memPairs.mpr ⟨3,le_rfl,tr p y z⟩
  have pos := atLeast28 h
  have pt := card_le_card inc
  have jc := card_le_card i
  have short := boundShort o (.inl rfl) (v.trans sub) tri
  have bound : 3*P.card + T.card + J.card ≤ 20 ∨ 3*P.card + T.card ≤ 5 := by
    rcases J.eq_empty_or_nonempty with rfl|⟨p,x⟩
    · left;rw [card_empty];omega
    have sm := jam o (u.trans sub) ns (fun y => disjoint_left.mp d y x) (sub (i x))
      (show Witness (H \ b.B) p 4 from by
        obtain ⟨pc,W,w,t,c,y⟩ := (mk p x).four
        exact ⟨pc,W,w.trans s,t,c,y⟩)
    have y : T \ P ⊆ hit b.B (H \ b.B) 3 := by
      intro q m
      obtain ⟨m,n⟩ := mem_sdiff.mp m
      exact mem_filter.mpr ⟨sub (v m),tr q m n⟩
    have := (card_le_card y).trans_lt (hitBound o (j:=3) (r:=2) (by decide) rfl)
    have := card_sdiff_add_card_eq_card inc
    right; omega
  by_cases e : b.a=2
  · have := tenPairs a h ne e s (i.trans sub) mk
    have := fortyPairs a h e
    omega
  have := enoughPairs h e
  omega

/-- Four times the local weight is a sum of three indicators. -/
def wt (P T J : Fam α) (p : Finset α) : ℝ :=
  ((if p ∈ P then 3 else 0)+(if p ∈ T then 1 else 0)+(if p ∈ J then 1 else 0))/4

lemma wtSum (U P T J : Fam α) :
    4*(∑ p ∈ U, wt P T J p) =
      3*((U ∩ P).card:ℝ)+(U ∩ T).card+(U ∩ J).card := by
  have term (Z : Fam α) (r : ℝ) :
      (∑ p ∈ U, if p ∈ Z then r else 0) = r*((U ∩ Z).card:ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    have e : U.filter (fun p => p ∈ Z) = U ∩ Z := by ext; simp
    rw [e]
  unfold wt
  rw [← sum_div,sum_add_distrib,sum_add_distrib,term,term,term]
  ring

lemma paySix (a : Adm (6*m) H) (h : Choice true 6 m H b) (ne : m ≠ 3)
    (s : G ⊆ H \ b.B) (marks : ∀ p ∈ M, Nested G p) :
    11/4 * (b.B.card:ℝ) ≤
      (∑ p ∈ zone 6 b, (1 - if p ∈ shadow (H \ b.B) then 1 else
        wt (near G) (pairs G 3) M p))-1 := by
  let D := shadow (H \ b.B)
  let N := region b ∩ (D ∪ near G)
  let T := region b ∩ (D ∪ pairs G 3)
  let J := region b ∩ (M \ D)
  have inc : N ⊆ T := inter_subset_inter Subset.rfl (union_subset_union Subset.rfl near3)
  have dis : Disjoint N J := by
    apply disjoint_left.mpr
    intro p u v
    obtain ⟨i,j⟩ := mem_sdiff.mp (mem_inter.mp v).2
    exact (marks p i).1 ((mem_union.mp (mem_inter.mp u).2).resolve_left j)
  have ns : N ⊆ near (H \ b.B) :=
    inter_subset_right.trans (union_subset (shNear (restricted a sdiff_subset).1) (nearMono s))
  have tr : ∀ p ∈ T, p ∉ N → Witness (H \ b.B) p 3 := by
    intro p i n
    obtain ⟨u,v⟩ := mem_inter.mp i
    have x := (mem_union.mp v).resolve_left (fun y => n (mem_inter.mpr ⟨u,mem_union_left _ y⟩))
    obtain ⟨pc,F,t,w,c,z⟩ := nearOrThree x (fun y => n (mem_inter.mpr ⟨u,mem_union_right _ y⟩))
    exact ⟨pc,F,t.trans s,w,c,z⟩
  have l := localLoss a h ne s (show N ⊆ region b from inter_subset_left)
    (show T ⊆ region b from inter_subset_left) (show J ⊆ region b from inter_subset_left)
    inc dis ns tr (fun p y => marks p (mem_sdiff.mp (mem_inter.mp y).2).1)
  have z (p : Finset α) : (if p ∈ shadow (H \ b.B) then 1 else wt (near G) (pairs G 3) M p)
      = wt (D ∪ near G) (D ∪ pairs G 3) (M \ D) p := by
    change (if p ∈ D then 1 else _) = _
    by_cases d : p ∈ D
    · norm_num [wt,d]
    simp [wt,d]
  rw [regionEq]
  simp_rw [z]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,h.toAvailable.card]
  have c : 66*(b.a:ℝ)+4+(3*(N.card:ℝ)+T.card+J.card) ≤ 4*((region b).card:ℝ) := by
    exact_mod_cast l
  unfold N T J at c
  push_cast
  linarith only [c,wtSum (region b) (D ∪ near G) (D ∪ pairs G 3) (M \ D)]

lemma initial (a : Adm (6*m) G) (hm : 2 ≤ m) (six : NoSix G) :
    ∃ M, (∀ p ∈ M, Nested G p) ∧
      Weights (6*m) G (11/4) (wt (near G) (pairs G 3) M) := by
  obtain ⟨M,marks,weight⟩ := precise61 a (by omega) (dvd_mul_right 6 m) six
  have s1 : near G ⊆ pairs G (6*m) := near3.trans (monoPairs Subset.rfl (by omega))
  have s2 : pairs G 3 ⊆ pairs G (6*m) := monoPairs Subset.rfl (by omega)
  have s3 : M ⊆ pairs G (6*m) :=
    fun p y => memPairs.mpr ⟨4,by omega,(marks p y).four⟩
  refine ⟨M,marks,?_,?_,?_⟩
  · intro p
    have forbid : p ∈ M → p ∉ near G := fun y => (marks p y).1
    unfold wt
    split_ifs <;> norm_num
    tauto
  · intro p pos
    by_contra out
    have n1 : p ∉ near G := fun u => out (s1 u)
    have n2 : p ∉ pairs G 3 := fun u => out (s2 u)
    have n3 : p ∉ M := fun u => out (s3 u)
    exact pos (by simp [wt,n1,n2,n3])
  have n := wtSum (pairs G (6*m)) (near G) (pairs G 3) M
  rw [inter_eq_right.mpr s1,inter_eq_right.mpr s2,inter_eq_right.mpr s3] at n
  have v : 11*(G.card:ℝ) ≤ 3*((near G).card:ℝ)+(pairs G 3).card+M.card := by
    exact_mod_cast weight
  linarith

theorem via63 (a : Adm (6*m) H) (hm : 2 ≤ m) (ne : m ≠ 3) :
    11*H.card ≤ 4*(pairs H (6*m)).card := by
  obtain ⟨l,s⟩ := terminates true 6 m H
  obtain ⟨M,marks,wt⟩ := initial (restricted a (afterSub H l)) hm (noTightD hm s)
  have pay := massBound a hm s wt (totalGain a s
    (fun _ sub _ h tail => paySix (restricted a sub) h ne tail marks))
  have c : 11*(H.card:ℝ) ≤ 4*((pairs H (6*m)).card:ℝ) := by linarith
  exact_mod_cast c

/-- The separate case m = 3 uses only witnesses of sizes at most
    four on the remaining system and the new common subsum argument. -/
theorem finite62 (a : Adm (6*m) H) (hm : 2 ≤ m) :
    11*H.card ≤ 4*(pairs H (6*m)).card := by
  by_cases ne : m=3
  · subst m
    exact (Eighteen.restore18 a).trans
      (Nat.mul_le_mul_left 4 (card_le_card (monoPairs Subset.rfl (by decide))))
  exact via63 a hm ne

theorem allCases (a : Adm (6*m) H) (hm : 2 ≤ m) :
    11*H.card ≤ 4*(V H).card.choose 2 := by
  have cap : pairs H (6*m) ⊆ allP H := filter_subset _ _
  have c := (finite62 a hm).trans (Nat.mul_le_mul_left 4 (card_le_card cap))
  rwa [allP,card_powersetCard] at c

end
end BES.Revision.SixCase
end
