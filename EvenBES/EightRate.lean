module
public import EightMulti
@[expose] public section
namespace BES.Eight
open Seven Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k : ℕ}

variable {I C E : Finset (Fam α)}

def used (L : Fam α) (C E : Finset (Fam α)) (p : Finset α) := active L E p ∧ ¬ fast C p
def slot (L : Fam α) (C E : Finset (Fam α)) (p : Finset α) := hitB C E p ∨ used L C E p
lemma slots (f : Frame G M L C E) (x : A ∈ C) : cnt (allP A) (slot L C E) ≤ 4 := by
  apply le_trans _ ((lemma82 f.a (f.aa x).sub (f.aa x).t).1 (f.aa x).c)
  apply cntBound
  rintro p u (v|v) <;> exact mem_sdiff.mpr ⟨u,fun h => v.2 ⟨A,x,h⟩⟩

lemma splitBound (x : inside C p) (v : active L E p) :
    splitPay C E (mark L p) p ≤ fee (used L C E p) 14 + fee (oddEnd L C E p) 14 := by
  have o : Own C E p := ⟨x,v.1⟩
  unfold splitPay
  split
  next h =>
    have e : fast C h.choose → oddEnd L C E p :=
      fun y => ⟨v,_,h.choose_spec.1,h.choose_spec.2,y⟩
    simp only [send,o,ite_true,fee,used,v,true_and]
    split_ifs <;> first | omega | grind
  exact Nat.zero_le _

lemma activeCost (f : Frame G M L C E) (x : A ∈ C) (u : p ∈ allP A) (v : active L E p) :
    aCost L C E p = price L (splitPay C E) (mark L p) p := by
  have m := freeShadow f.clean v.2.1 v.2.2 (.inl rfl)
  have n := mt (noTwo f x u) m
  have k : ¬ Long L p := noLong f x u v u
  simp [aCost,v.1,Seven.score,light,m,n,mid,v.2,Seven.far,k]

lemma kinds (f : Frame G M L C E) (x : A ∈ C) (u : p ∈ allP A) :
    let c := aCost L C E p
    c = 0 ∨ (single L E p ∧ c ≤ 31) ∨ (full C E p ∧ c = 31) ∨
      (part C E p ∧ c ≤ 12 ∧ (¬ Long L p → c ≤ 10)) ∨
      (active L E p ∧ c ≤ 26 + fee (used L C E p) 2) ∨ (Long L p ∧ c ≤ 2) := by
  dsimp only
  by_cases h : inside E p
  · by_cases j : fast C p
    · exact .inl (by simp [aCost,h,j])
    by_cases y : fast E p
    · exact .inr (.inr (.inl ⟨⟨⟨h,j⟩,y⟩,by simp [aCost,h,j,y]⟩))
    refine .inr (.inr (.inr (.inl ⟨⟨⟨h,j⟩,y⟩,?_,fun n => ?_⟩)))
    · simp only [aCost,h,j,y,ite_true,ite_false];split <;> omega
    · simp [aCost,h,j,y,n]
  by_cases m : p ∈ shadow L
  · exact .inr (.inl ⟨⟨h,m⟩,by rw [aCost,ite_eq_right h];exact ceiling f.clean (fairPay C E)⟩)
  have n := mt (noTwo f x u) m
  by_cases v : active L E p
  · refine .inr (.inr (.inr (.inr (.inl ⟨v,?_⟩))))
    rw [activeCost f x u v,price,ite_eq_right n]
    have b := splitBound (C:=C) ⟨A,x,u⟩ v
    unfold fee at *
    split_ifs at b ⊢ <;> omega
  have z : mid L (splitPay C E) p = 0 := by
    by_contra bad
    exact v ⟨h,midSpec bad⟩
  by_cases g : Long L p
  · exact .inr (.inr (.inr (.inr (.inr ⟨g,by simp [aCost,h,Seven.score,light,m,n,z,Seven.far,g]⟩))))
  exact .inl (by simp [aCost,h,Seven.score,light,m,n,z,Seven.far,g])

lemma eachMulti (f : Frame G M L C E) (x : A ∈ C) (l : 2 ≤ cnt (allP A) (active L E))
    (u : p ∈ allP A) {j : ℕ} (lo : 14 ≤ j) (big : Atom L E p → 30 ≤ j) :
    aCost L C E p ≤ 1 + fee (slot L C E p) 13 + fee (token L C E p) j := by
  rcases kinds f x u with z|⟨s,h⟩|⟨y,h⟩|⟨b,h,_⟩|⟨v,_⟩|⟨g,h⟩
  · omega
  · have := big (atomSingle f s)
    rw [show fee (token L C E p) j = j from ite_eq_left (.inl s : token L C E p)]
    omega
  · have := big (multiFull f x l u y)
    rw [show fee (token L C E p) j = j from ite_eq_left (.inr (.inl y) : token L C E p)]
    omega
  · rw [show fee (slot L C E p) 13 = 13 from ite_eq_left (.inl b.1 : slot L C E p)]
    omega
  · obtain ⟨q,m,n⟩ := alt l p
    have ex := noExtend f x u v (mem_filter.mp m).1 (mem_filter.mp m).2 n
    have b := splitBound (C:=C) ⟨A,x,u⟩ v
    rw [activeCost f x u v,price,ite_eq_right (mt (noTwo f x u) (freeShadow f.clean v.2.1 v.2.2 (.inl rfl))),
      ite_eq_right ex]
    have y : used L C E p → slot L C E p := Or.inr
    have z : oddEnd L C E p → token L C E p := fun g => .inr (.inr g)
    unfold fee at *
    split_ifs <;> first | omega | grind
  obtain ⟨q,m⟩ := card_pos.mp (show 0 < cnt (allP A) (active L E) by omega)
  exact (noLong f x (mem_filter.mp m).1 (mem_filter.mp m).2 u g).elim

lemma eachSmall (f : Frame G M L C E) (x : A ∈ C) (u : p ∈ allP A)
    {d j : ℕ} (lo : 10 ≤ d) (ext : Long L p → 12 ≤ d ∧ 2 ≤ j) :
    aCost L C E p ≤ fee (single L E p) 31 + fee (full C E p) 31 + fee (part C E p) d +
      fee (active L E p) 26 + fee (used L C E p) 2 + j := by
  rcases kinds f x u with z|⟨s,h⟩|⟨y,h⟩|⟨b,h,k⟩|⟨v,h⟩|⟨g,h⟩
  · omega
  · unfold fee;rw [ite_eq_left s];omega
  · unfold fee;rw [ite_eq_left y];omega
  · unfold fee;rw [ite_eq_left b]
    by_cases g : Long L p
    · have := ext g;omega
    have := k g;omega
  · unfold fee at *;rw [ite_eq_left v];omega
  · have := ext g;omega

end
end BES.Eight
end
