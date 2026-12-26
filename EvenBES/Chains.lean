module
public import Lemma82
@[expose] public section
open Finset
namespace BES.Chains
variable {α : Type} [DecidableEq α] {G S T A K : Fam α} {k : ℕ} {p q : Finset α}

def Forces (S : Fam α) (p : Finset α) (K : Fam α) : Prop :=
  ∀ A ⊆ S, Tight A → p ⊆ V A → K ⊆ A

structure Piece (G T K : Fam α) (p q : Finset α) : Prop where
  sub : T ⊆ G
  tight : Tight T
  core : K ⊆ T
  kt : Tight K
  size : K.card = 3 ∨ K.card = 4
  left : p.card = 2
  right : q.card = 2
  diff : p ≠ q
  pin : p ⊆ V T
  qin : q ⊆ V T
  first : Forces T p K
  last : Forces T q K

-- Index the nonempty sequence by its edge union, boundary pairs and last kernel.
-- The list records pieces and kernels in reverse order, newest first.
abbrev History (α : Type) := List (Fam α × Fam α)
inductive Trail (G : Fam α) : History α → Fam α → Finset α → Finset α → Fam α → Prop
  | one {T K : Fam α} {p q : Finset α} : Piece G T K p q → Trail G [(T,K)] T p q K
  | add {xs : History α} {S T J K : Fam α} {x p q : Finset α} : Trail G xs S x p J → Piece G T K p q →
      (∀ z ∈ xs, ¬ K ⊆ z.1 ∧ ¬ z.2 ⊆ T) →
      Trail G ((T,K)::xs) (S ∪ T) x q K

def total (xs : History α) := (xs.map fun z => z.1.card).sum
def Across (xs : History α) (S : Fam α) : Prop :=
  ∀ A ⊆ S, Tight A → (∃ z ∈ xs, A ⊆ z.1) ∨
    ∃ z ∈ xs, ∃ w ∈ xs, z ≠ w ∧ z.2 ⊆ A ∧ w.2 ⊆ A ∧
      Disjoint z.2 w.2 ∧ 6 ≤ A.card

-- Interface equalities at every step, with the very same input labels.
inductive Joined (G : Fam α) : History α → Fam α → Finset α → Finset α → Prop
  | one {T K : Fam α} {p q : Finset α} : Piece G T K p q → Joined G [(T,K)] T p q
  | add {xs : History α} {S T K : Fam α} {x p q : Finset α} : Joined G xs S x p → Piece G T K p q → Disjoint S T →
      V S ∩ V T = p → Joined G ((T,K)::xs) (S ∪ T) x q

structure Result (k : ℕ) (G : Fam α) (xs : History α) (S : Fam α)
    (x p : Finset α) (J : Fam α) : Prop where
  sub : S ⊆ G
  tight : Tight S
  count : S.card = total xs
  small : total xs < k
  joined : Joined G xs S x p
  separated : xs.Pairwise (fun z w => Disjoint z.1 w.1)
  members : ∀ z ∈ xs, z.1 ⊆ S
  left : x ⊆ V S
  right : p ⊆ V S
  diff : x ≠ p
  tailCore : ∃ z ∈ xs, z.2 = J
  core : J ⊆ S
  size : J.card = 3 ∨ J.card = 4
  force : Forces S p J
  across : Across xs S

lemma splitTight (a : Adm k G) (hs : S ⊆ G) (ht : T ⊆ G)
    (s : Tight S) (t : Tight T) (bound : (S ∪ T).card ≤ k)
    (eq : V S ∩ V T = p) (pc : p.card = 2)
    (sub : A ⊆ S ∪ T) (ta : Tight A) (l : ¬ A ⊆ S) (r : ¬ A ⊆ T) :
    Tight (A ∩ S) ∧ Tight (A ∩ T) ∧ p ⊆ V (A ∩ S) ∧ p ⊆ V (A ∩ T) := by
  have as' : (A ∩ S).Nonempty := by
    by_contra h
    apply r
    intro e he
    exact (mem_union.mp (sub he)).resolve_left (fun m => h ⟨e,mem_inter.mpr ⟨he,m⟩⟩)
  have at' : (A ∩ T).Nonempty := by
    by_contra h
    apply l
    intro e he
    exact (mem_union.mp (sub he)).resolve_right (fun m => h ⟨e,mem_inter.mpr ⟨he,m⟩⟩)
  have u := sub.trans (union_subset hs ht)
  obtain ⟨st,_,se,_⟩ := uncross a u hs ta s as'
    ((card_le_card (union_subset sub subset_union_left)).trans bound)
  obtain ⟨tt,_,te,_⟩ := uncross a u ht ta t at'
    ((card_le_card (union_subset sub subset_union_right)).trans bound)
  have le : V (A ∩ S) ∩ V (A ∩ T) ⊆ p := by
    rw [← eq]
    exact inter_subset_inter (monoV inter_subset_right) (monoV inter_subset_right)
  have un : (A ∩ S) ∪ (A ∩ T) = A := by
    ext e
    simp only [mem_union,mem_inter]
    have h : e ∈ A → e ∈ S ∨ e ∈ T := fun he => mem_union.mp (sub he)
    grind
  have j := counts (A ∩ S) (A ∩ T)
  rw [un] at j
  have c := card_union_le (A ∩ S) (A ∩ T)
  rw [un] at c
  have m := ta.2
  have n := st.2
  have b := tt.2
  have E := eq_of_subset_of_card_le le (by omega)
  exact ⟨st,tt,E ▸ inter_subset_left,E ▸ inter_subset_right⟩

variable {xs : History α} {x : Finset α} {J : Fam α}

lemma fresh (a : Adm k G) (prev : Result k G xs S x p J)
    (f : Piece G T K p q) (new : ∀ z ∈ xs, ¬ K ⊆ z.1 ∧ ¬ z.2 ⊆ T)
    (bound : S.card + T.card ≤ k) : Disjoint S T := by
  by_contra h
  obtain ⟨t,_,e,_⟩ := uncross a prev.sub f.sub prev.tight f.tight
    (not_disjoint_iff_nonempty_inter.mp h) ((card_union_le _ _).trans bound)
  have m := f.first _ inter_subset_right t (by rw [e]; exact subset_inter prev.right f.pin)
  rcases prev.across K (m.trans inter_subset_left) f.kt with
    ⟨z,hz,l⟩ | ⟨_,_,_,_,_,_,_,_,c⟩
  · exact (new z hz).1 l
  · have := f.size
    omega


lemma extend (a : Adm k G) (prev : Result k G xs S x p J)
    (f : Piece G T K p q) (new : ∀ z ∈ xs, ¬ K ⊆ z.1 ∧ ¬ z.2 ⊆ T)
    (bound : S.card + T.card ≤ k) :
    Result k G ((T,K)::xs) (S ∪ T) x q K := by
  have d := fresh a prev f new bound
  have m := subset_inter prev.right f.pin
  have h := card_le_card m
  have pc := f.left
  obtain ⟨t,lt,c⟩ := glue a prev.sub f.sub prev.tight f.tight d bound (by omega)
  have eq := (eq_of_subset_of_card_le m (by omega)).symm
  have notOld : ¬ q ⊆ V S := by
    intro o
    have l := eq_of_subset_of_card_le (subset_inter o f.qin) (by rw [c,f.right])
    exact f.diff (eq.symm.trans l.symm)
  have split := fun A sub ta l r => splitTight (A := A) a prev.sub f.sub prev.tight
    f.tight ((card_union_le _ _).trans bound) eq pc sub ta l r
  have cs := card_union_of_disjoint d
  have co : (S ∪ T).card = total ((T,K)::xs) := by
    rw [cs,prev.count]
    simp [total, Nat.add_comm]
  refine ⟨union_subset prev.sub f.sub,t,co,by omega,.add prev.joined f d eq,
    List.pairwise_cons.mpr ⟨?_,prev.separated⟩,?_,prev.left.trans (monoV subset_union_left),
    f.qin.trans (monoV subset_union_right),fun e => notOld (e ▸ prev.left),
    ⟨(T,K),by simp,rfl⟩,f.core.trans subset_union_right,f.size,?_,?_⟩
  · exact fun z hz => Disjoint.mono_right (prev.members z hz) d.symm
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact subset_union_right
    · exact (prev.members z h).trans subset_union_left
  · intro A sub ta v
    by_cases r : A ⊆ T
    · exact f.last A r ta v
    have l : ¬ A ⊆ S := fun u => notOld (v.trans (monoV u))
    obtain ⟨_,rt,_,pr⟩ := split A sub ta l r
    exact (f.first _ inter_subset_right rt pr).trans inter_subset_left
  · intro A sub ta
    by_cases r : A ⊆ T
    · exact .inl ⟨(T,K),by simp,r⟩
    by_cases l : A ⊆ S
    · rcases prev.across A l ta with ⟨z,hz,g⟩ | ⟨z,hz,w,hw,u⟩
      · exact .inl ⟨z,List.mem_cons_of_mem _ hz,g⟩
      · exact .inr ⟨z,List.mem_cons_of_mem _ hz,w,List.mem_cons_of_mem _ hw,u⟩
    obtain ⟨st,rt,pl,pr⟩ := split A sub ta l r
    have ja : J ⊆ A := (prev.force _ inter_subset_right st pl).trans inter_subset_left
    have ka : K ⊆ A := (f.first _ inter_subset_right rt pr).trans inter_subset_left
    have dis := Disjoint.mono prev.core f.core d
    have lower := card_le_card (union_subset ja ka)
    rw [card_union_of_disjoint dis] at lower
    have j := prev.size
    have k' := f.size
    obtain ⟨z,hz,e⟩ := prev.tailCore
    have ne : z ≠ (T,K) := by
      intro u
      exact (new z hz).1 (by rw [u]; exact f.core)
    exact .inr ⟨z,List.mem_cons_of_mem _ hz,(T,K),by simp,ne,by rwa [e],ka,
      by rw [e]; exact dis,by omega⟩

theorem lemma54 (a : Adm k G) (seq : Trail G xs S x p J) (bound : total xs ≤ k) :
    Result k G xs S x p J := by
  induction seq with
  | @one T K p q f =>
    have c : total [(T,K)] = T.card := by simp [total]
    have l := (a.2 T f.sub f.tight.1 (by omega)).2
    have u := f.tight.2
    refine ⟨f.sub,f.tight,c.symm,by omega,.one f,by simp,?_,f.pin,f.qin,f.diff,
      ⟨(T,K),by simp,rfl⟩,f.core,f.size,f.last,?_⟩
    · intro z hz; simp at hz; subst z; exact Subset.rfl
    · exact fun A h _ => .inl ⟨(T,K),by simp,h⟩
  | @add xs S T J K x p q _ f new ih =>
    have e : total ((T,K)::xs) = T.card + total xs := by simp [total]
    have prev := ih (by omega)
    have co := prev.count
    exact extend a prev f new (by omega)

theorem noCycle (a : Adm k G) (seq : Trail G xs S x x J) : k < total xs := by
  by_contra! h
  exact (lemma54 a seq h).diff rfl
#print axioms splitTight
#print axioms fresh
#print axioms extend
#print axioms lemma54
#print axioms noCycle
end BES.Chains
end
