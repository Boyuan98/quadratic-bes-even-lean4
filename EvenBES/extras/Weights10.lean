module
public import Order10
public import Revision

/- Use the records of the sequential procedure to pay for the requests.
   The extra request is chosen once per root after level 3. Its outcome
   never changes the lists, filled nodes, or stopping rule. -/
@[expose] public section
namespace BES.Order10
open Finset BES.Tree Seven Ten Ten.Model TypeA Six Eight Nine Block
open BES.Revision.Sparse
open scoped Classical
noncomputable section

variable {α : Type} [DecidableEq α] {G M L R : Fam α} {m j : ℕ} {p : Finset α}
  {Ξ : Finset (Model m L)} {C E : Finset (Fam α)}

abbrev Timetable (m : ℕ) (L : Fam α) := Model m L → Schedule

/-- Before scanning, choose the images of the three root vertices and
    an ordering rule at each primary. At this point no model is needed. -/
structure Choices (L : Fam α) where
  root : (R D : Fam α) → First L R D → ℕ → α
  vertices : ∀ R D h, base.image (root R D h) = V R
  tip : ∀ R D h, seed.image (root R D h) ∈ gaps D
  order : (D : Fam α) → primary L D → Order α

theorem choicesExist (a : Clean L) : Nonempty (Choices L) := by
  have r (R D : Fam α) (h : First L R D) := initialImages a h
  refine ⟨⟨fun R D h => (r R D h).choose,
    fun R D h => (r R D h).choose_spec.1,fun R D h => (r R D h).choose_spec.2,?_⟩⟩
  intro D h
  exact (orderExists (show Nonempty α from ⟨(r h.choose D h.choose_spec).choose 0⟩)).some

def Choices.face (a : Choices L) (t : Model m L) :=
  a.order t.D ⟨t.R,t.first⟩

def initial (a : Choices L) (t : Model m L) := a.root t.R t.D t.first

def Controls (a : Choices L) (Ξ : Finset (Model m L)) :=
  ∀ t ∈ Ξ, follows t (a.face t) ∧ ∀ i ∈ base, t.f i = initial a t i

/-- Complete exactly one copy for each primary, respecting all choices.
    The family is independent of the schedules used later. -/
theorem selectModels (w : Clean L) (a : Choices L) (m : ℕ) :
    ∃ Ξ : Finset (Model m L), coherent Ξ ∧ Ξ.card = (prim L).card ∧ Controls a Ξ := by
  suffices ∀ Y ⊆ prim L, ∃ Ξ : Finset (Model m L), coherent Ξ ∧
      Ξ.image (fun t => t.D) = Y ∧ Controls a Ξ by
    obtain ⟨Ξ,c,h,k⟩ := this _ Subset.rfl
    exact ⟨Ξ,c,by rw [← h,card_image_of_injOn c],k⟩
  intro Y
  induction Y using Finset.induction_on with
  | empty => exact fun _ => ⟨∅,by simp [coherent],by simp,by simp [Controls]⟩
  | @insert D Y n ih =>
    intro sub
    obtain ⟨Ξ,c,e,z⟩ := ih ((subset_insert _ _).trans sub)
    obtain ⟨R,y⟩ := (mem_filter.mp (sub (mem_insert_self _ _))).2
    obtain ⟨t,u,b,f,k⟩ := completion w (a.order D ⟨R,y⟩) m (a.root R D y) y
      (a.vertices _ _ _) (a.tip _ _ _)
    have ne : ∀ v ∈ Ξ, v.D ≠ t.D := fun v i r =>
      n (by rw [← e];exact mem_image.mpr ⟨_,i,r.trans b⟩)
    refine ⟨insert t Ξ,?_,by rw [image_insert,e,b],?_⟩
    · intro p x q r eq
      change p.D = q.D at eq
      rcases mem_insert.mp x with rfl|i <;> rcases mem_insert.mp r with rfl|j
      · rfl
      · exact (ne _ j eq.symm).elim
      · exact (ne _ i eq).elim
      exact c i j eq
    intro v hv
    rcases mem_insert.mp hv with rfl|i
    · subst D R
      exact ⟨k,f⟩
    exact z v i

def trace (a : Choices L) (u : Timetable m L) (t : Model m L) (j : ℕ) :=
  run L (a.face t) (initial a t) (u t) j

/-- Read the image in the register, with no reference to the static
    request predicate. Only levels 2 through 3m are request levels. -/
def askedFor (a : Choices L) (u : Timetable m L) (Ξ : Finset (Model m L))
    (p : Finset α) (j : ℕ) :=
  2 ≤ j ∧ j ≤ 3*m ∧ ∃ t ∈ Ξ, ∃ I ∈ (trace a u t j).reg.asked,
    (key I).image (trace a u t j).reg.f = p

theorem askedForIff (a : Choices L) (u : Timetable m L) (q₀ : Controls a Ξ) (w : 2 ≤ j) :
    askedFor a u Ξ p j ↔ request Ξ p j := by
  constructor
  · rintro ⟨_,l,t,b,I,x,q⟩
    obtain ⟨y,h⟩ := q₀ t b
    have s := (requests y h (u t) w l I).1.mp x
    exact ⟨t,b,I,s,(actualPairs y h (u t) s).2.symm.trans q⟩
  rintro ⟨t,b,I,s,q⟩
  obtain ⟨y,h⟩ := q₀ t b
  exact ⟨w,s.2.1,t,b,I,(requests y h (u t) w s.2.1 I).1.mpr s,
    (actualPairs y h (u t) s).2.trans q⟩

/-- Cross a continuing primary with any different primary at that root.
    Use the status just after size five, not after all requests. -/
def options (a : Choices L) (u : Timetable m L) (Ξ : Finset (Model m L)) (R : Fam α) :=
  (allP L).filter fun p => ∃ t ∈ Ξ, t.R = R ∧ ∃ B, First L t.R B ∧ B ≠ t.D ∧
    (trace a u t 3).live ∧ p ∈ locks (t.R ∪ t.D ∪ B)

theorem optionsEq (a : Choices L) (u : Timetable m L) (q₀ : Controls a Ξ) (hm : 2 ≤ m) :
    options a u Ξ R = extraPairs Ξ R := by
  have k (t : Model m L) (i : t ∈ Ξ) : (trace a u t 3).live ↔ t.Big :=
    (exactRun (q₀ t i).1 (q₀ t i).2 (u t) (show 3 ≤ 3*m by omega)).1
  ext p
  rw [options,extraPairs,mem_filter,mem_filter]
  constructor
  · rintro ⟨g,t,i,w,B,b,n,y,q⟩
    exact ⟨g,t,i,w,B,⟨b,n,(k t i).mp y⟩,q⟩
  rintro ⟨g,t,i,w,B,c,q⟩
  exact ⟨g,t,i,w,B,c.b,c.ne,(k t i).mpr c.big,q⟩

def one (s : Fam α) : Fam α := if h : s.Nonempty then {h.choose} else ∅

def bonus (a : Choices L) (u : Timetable m L) (Ξ : Finset (Model m L)) (p : Finset α) :=
  ∃ R ∈ ones L, p ∈ one (options a u Ξ R)

theorem bonusIff (a : Choices L) (u : Timetable m L) (q₀ : Controls a Ξ) (hm : 2 ≤ m) :
    bonus a u Ξ p ↔ crossPair Ξ p := by
  have e : ∀ R, one (options a u Ξ R) = extra Ξ R := by
    intro R
    rw [optionsEq a u q₀ hm]
    rfl
  simp only [bonus,e,crossPair]

/-- A pair in the two-shadow receives 150. On other pairs the first
    request level pays for gaps. Only the next level and the bonus use
    the rate 30. Higher levels use 3. -/
def paid (a : Choices L) (u : Timetable m L) (Ξ : Finset (Model m L))
    (C E : Finset (Fam α)) (p : Finset α) : ℕ :=
  if p ∈ near L then 150 else
    (if askedFor a u Ξ p 2 then
      if Ext L (mark L p) 5 then 150 else split75 C E (mark L p) p
    else 0) +
    (if askedFor a u Ξ p 3 ∨ bonus a u Ξ p then 30
     else if ∃ j, 4 ≤ j ∧ askedFor a u Ξ p j then 3 else 0)

theorem paidEq (a : Choices L) (u : Timetable m L) (q₀ : Controls a Ξ) (hm : 2 ≤ m) :
    paid a u Ξ C E = weight Ξ C E := by
  funext p
  have l : (∃ j, 4 ≤ j ∧ askedFor a u Ξ p j) ↔ ∃ j, 4 ≤ j ∧ request Ξ p j := by
    constructor
    · rintro ⟨j,x,y⟩
      exact ⟨j,x,(askedForIff a u q₀ (by omega)).mp y⟩
    rintro ⟨j,x,y⟩
    exact ⟨j,x,(askedForIff a u q₀ (by omega)).mpr y⟩
  have e : askedFor a u Ξ p 2 ↔ early Ξ p := askedForIff a u q₀ le_rfl
  by_cases k : p ∈ near L
  · simp [paid,weight,k]
  simp only [paid,weight,Model.low,units,k,not_false_eq_true,and_true,
    l,e,askedForIff a u q₀ (by decide : 2 ≤ 3),bonusIff a u q₀ hm]


/-- The two integer estimates for the actual scan, including the gain
    when all pairs in the deleted blocks are assigned full weight. -/
theorem budgets (h : Residual 12 m G) (hm : 2 ≤ m) (f : Frame G M L C E)
    (a : Choices L) (u : Timetable m L) (q₀ : Controls a Ξ)
    (c : coherent Ξ) (e : Ξ.card = (prim L).card) :
    let w := paid a u Ξ C E
    (450*factor m-150)*L.card ≤ (∑ p ∈ allP L, w p)*factor m ∧
    (∑ p ∈ allP L, w p) + 450*(4*C.card+6*E.card) ≤
      ∑ p ∈ allP G, Revision.Sparse.update C E w p := by
  rw [paidEq a u q₀ hm]
  exact ⟨exactTotal f.clean (restrictOrd (weaken h) f.ll) hm c e,gainVia83 h hm f c e⟩

def beforeBlocks (a : Choices L) (u : Timetable m L) (Ξ : Finset (Model m L))
    (C E : Finset (Fam α)) (p : Finset α) : ℝ := paid a u Ξ C E p / (150 : ℝ)

def afterBlocks (a : Choices L) (u : Timetable m L) (Ξ : Finset (Model m L))
    (C E : Finset (Fam α)) (p : Finset α) : ℝ :=
  Revision.Sparse.update C E (paid a u Ξ C E) p / (150 : ℝ)

/-- No hypothesis on the models or the schedules remains. The structural
    assumptions are those in the residual step. Choices come before the
    lists. Every enumeration has the same pointwise weight. -/
theorem sequential (hm : 2 ≤ m) (h : Residual 12 m G) :
    ∃ M L C E, Frame G M L C E ∧ Nonempty (Choices L) ∧ ∀ a : Choices L,
      ∃ Ξ : Finset (Model m L), coherent Ξ ∧ Ξ.card = (prim L).card ∧
        Controls a Ξ ∧ ∀ u : Timetable m L,
          paid a u Ξ C E = weight Ξ C E ∧
          Weights (6*m) L (coeff m) (beforeBlocks a u Ξ C E) ∧
          Weights (12*m) G (coeff m) (afterBlocks a u Ξ C E) ∧
          Thin G (afterBlocks a u Ξ C E) ∧
          ∀ p, afterBlocks a u Ξ C E p ≠ 0 → p ∈ pairs G (6*m) := by
  obtain ⟨M,L,C,E,f⟩ := decompose h.small
  refine ⟨M,L,C,E,f,choicesExist f.clean,fun a => ?_⟩
  obtain ⟨Ξ,c,e,b⟩ := selectModels f.clean a m
  refine ⟨Ξ,c,e,b,fun u => ⟨paidEq a u b hm,?_⟩⟩
  have x : beforeBlocks a u Ξ C E = assign Ξ C E := by
    funext p
    rw [beforeBlocks,paidEq a u b hm]
    rfl
  have z : afterBlocks a u Ξ C E = restored Ξ C E := by
    funext p
    rw [afterBlocks,paidEq a u b hm]
    rfl
  rw [x,z]
  exact byBlocks h hm f c e

theorem sequentialLight (hm : 2 ≤ m) : LightInput α m (coeff m) := by
  intro G h
  obtain ⟨_,L,_,_,_,v,f⟩ := sequential hm h
  obtain ⟨_,_,_,_,b⟩ := f v.some
  obtain ⟨_,_,w,u,_⟩ := b (fun _ => scheduleExists.some)
  exact ⟨_,w,u⟩

/-- Feed the scan into the restoration argument for arbitrary admissible
    systems. This conclusion does not assume a decomposition, weights,
    regularity, or a choice of order. -/
theorem finite (hm : 2 ≤ m) (a : Adm (12*m) G) :
    coeff m * G.card ≤ ((pairs G (12*m)).card : ℝ) := by
  obtain ⟨p,q⟩ := coeffBounds m
  exact Revision.Subsums.finite94 hm p q (sequentialLight hm) a


section Limit
open Filter Topology Construct

theorem bound (hm : 2 ≤ m) (a : Adm (12*m) G) :
    (G.card : ℝ) ≤ answer (12*m) * (V G).card^2 := by
  have b : 2*((V G).card.choose 2 : ℝ) ≤ ((V G).card:ℝ)^2 := by
    have z : 2*(V G).card.choose 2 ≤ (V G).card^2 := by
      rw [Nat.choose_two_right,pow_two]
      have u := Nat.mul_le_mul_left (V G).card (Nat.sub_le (V G).card 1)
      omega
    exact_mod_cast z
  have p := (coeffBounds m).1
  have y := finite hm a
  have u : ((pairs G (12*m)).card:ℝ) ≤ ((V G).card.choose 2 : ℝ) := by
    exact_mod_cast pcount G (12*m)
  have eq : answer (12*m) = 1/(2*coeff m) := by
    rw [answer,ite_eq_right (by omega),ite_eq_right (by omega)]
    have nn := Nat.cast_nonneg (α:=ℝ) (BES.D (12*m))
    rw [div_eq_div_iff (by linarith) (by linarith)]
    unfold coeff
    have z : 2*(BES.D (12*m):ℝ)+1 ≠ 0 := by linarith
    field_simp
    ring
  rw [eq,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < 2*coeff m)]
  linarith

/-- Exactly the part of the extremal limit that uses Sections 10 and 11.
    The lower bound is shared with the revised main proof. -/
theorem sequentialLimit (m : ℕ) (hm : 2 ≤ m) :
    Tendsto (density (12*m)) atTop
      (𝓝 ((2*(BES.D (12*m):ℝ)+1)/(12*(BES.D (12*m):ℝ)+4))) := by
  have h : answer (12*m) = (2*(BES.D (12*m):ℝ)+1)/(12*(BES.D (12*m):ℝ)+4) := by
    rw [answer,ite_eq_right (by omega),ite_eq_right (by omega)]
  rw [← h]
  refine tendsto_order.mpr ⟨Revision.revisedLower _ (by omega) ⟨6*m,by omega⟩,?_⟩
  exact fun _ l => eventuallyFrom (fun _ hn => envelopeFrom (by omega) (baseline _)
    (fun _ => bound hm) hn) l

end Limit

end
end BES.Order10
end
