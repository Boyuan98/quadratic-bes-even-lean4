module
public import Paper
@[expose] public section
/-!
The extension added to Lemma 5.4. A round adds at most one attachment at
each piece. The assumptions separate attachments at the SAME piece only.
The assertion that all counted edges are distinct is a conclusion.
-/
namespace BES.Revision.Chain
open Finset BES.Chains
open scoped Classical
variable {α : Type} [DecidableEq α] {G A W K₀ : Fam α} {p q : Finset α} {k : ℕ}

lemma keeps (a : Adm k G) (s : A ⊆ G) (t : Tight A) (w : W ⊆ G)
    (small : (A ∪ W).card ≤ k) (pin : p ⊆ V A) (av : ¬ p ⊆ V W) (f : Forces A p K₀) :
    Forces (A ∪ W) p K₀ := by
  intro J h u x
  have e : (J ∩ A).Nonempty := by
    by_contra n
    have r : J ⊆ W := by
      intro e m
      exact (mem_union.mp (h m)).resolve_left fun v => n ⟨e,mem_inter.mpr ⟨m,v⟩⟩
    exact av (x.trans (monoV r))
  have c := (card_le_card (union_subset h (show A ⊆ A ∪ W from subset_union_left))).trans small
  obtain ⟨y,_,z,_⟩ := uncross a (h.trans (union_subset s w)) s u t e c
  exact (f _ inter_subset_right y (by rw [z]; exact subset_inter x pin)).trans inter_subset_left

structure Attachment (G A W : Fam α) (p q : Finset α) : Prop where
  sub : W ⊆ G
  tight : Tight W
  dis : Disjoint A W
  meet : 2 ≤ (V A ∩ V W).card
  left : ¬ p ⊆ V W
  right : ¬ q ⊆ V W

lemma enlarge (a : Adm k G) (d : Piece G A K₀ p q) (u : Attachment G A W p q)
    (small : (A ∪ W).card ≤ k) : Piece G (A ∪ W) K₀ p q := by
  have t := (glue a d.sub u.sub d.tight u.tight u.dis
    (by rwa [← card_union_of_disjoint u.dis]) u.meet).1
  exact ⟨union_subset d.sub u.sub,t,d.core.trans subset_union_left,d.kt,d.size,
    d.left,d.right,d.diff,d.pin.trans (monoV subset_union_left),
    d.qin.trans (monoV subset_union_left),
    keeps a d.sub d.tight u.sub small d.pin u.left d.first,
    keeps a d.sub d.tight u.sub small d.qin u.right d.last⟩

/-- The original project records histories in reverse chronological order. -/
def hist (F K : ℕ → Fam α) : ℕ → History α
  | 0 => []
  | n+1 => (F n,K n) :: hist F K n

def edges (F : ℕ → Fam α) : ℕ → Fam α
  | 0 => ∅
  | n+1 => edges F n ∪ F n

variable {F K : ℕ → Fam α} {P : ℕ → Finset α} {n t i j : ℕ}

omit [DecidableEq α] in
lemma histMem {z : Fam α × Fam α} :
    z ∈ hist F K n ↔ ∃ i < n, z = (F i,K i) := by
  induction n with
  | zero => simp [hist]
  | succ n ih =>
    rw [hist,List.mem_cons,ih]
    constructor
    · rintro (u|⟨i,h,u⟩)
      · exact ⟨_,Nat.lt_succ_self _,u⟩
      · exact ⟨i,by omega,u⟩
    · rintro ⟨i,h,u⟩
      by_cases e : i=n
      · exact .inl (e ▸ u)
      · exact .inr ⟨i,by omega,u⟩

omit [DecidableEq α] in
lemma histSum : total (hist F K n) = ∑ i ∈ range n, (F i).card := by
  induction n with
  | zero => simp [hist,total]
  | succ n ih =>
    rw [hist,sum_range_succ,← ih,add_comm]
    simp [total]

def Separate (F K : ℕ → Fam α) (n : ℕ) :=
  ∀ i < n, ∀ j < n, i ≠ j → ¬ K i ⊆ F j

lemma asTrail (h : 0 < n) (r : ∀ i < n, Piece G (F i) (K i) (P i) (P (i+1)))
    (s : Separate F K n) :
    Trail G (hist F K n) (edges F n) (P 0) (P n) (K (n-1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n = 0
    · subst n
      simpa [hist,edges] using Trail.one (r 0 (by decide))
    have prev := ih (by omega) (fun i l => r i (by omega))
      (fun i l j y => s i (by omega) j (by omega))
    rw [hist,edges,Nat.add_sub_cancel]
    apply Trail.add prev (r n (by omega))
    intro a m
    obtain ⟨i,l,rfl⟩ := histMem.mp m
    exact ⟨s n (by omega) i (by omega) (by omega), s i (by omega) n (by omega) (by omega)⟩

lemma splitRows (r : (hist F K n).Pairwise (fun x y => Disjoint x.1 y.1))
    (x : i < n) (y : j < n) (neq : i ≠ j) : Disjoint (F i) (F j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [hist,List.pairwise_cons] at r
    by_cases l : i = n
    · subst i
      exact r.1 _ (histMem.mpr ⟨j,by omega,rfl⟩)
    by_cases u : j = n
    · subst j
      exact (r.1 _ (histMem.mpr ⟨i,by omega,rfl⟩)).symm
    exact ih r.2 (by omega) (by omega)

/-- At each index there can be fewer attachments than rounds.
    Empty entries pad the remaining rounds. -/
structure Plan (G : Fam α) (F K : ℕ → Fam α) (P : ℕ → Finset α)
    (R : ℕ → ℕ → Fam α) (n T : ℕ) : Prop where
  pos : 0 < n
  pieces : ∀ i < n, Piece G (F i) (K i) (P i) (P (i+1))
  distinct : Separate F K n
  reserve : ∀ i < n, ∀ t < T, R i t = ∅ ∨ Attachment G (F i) (R i t) (P i) (P (i+1))
  short : ∀ i < n, ∀ t < T, ∀ j < n, (R i t).card < (K j).card
  localDis : ∀ i < n, ∀ u < T, ∀ t < T, u < t → Disjoint (R i u) (R i t)

variable {R : ℕ → ℕ → Fam α} {T : ℕ}

def stage (F : ℕ → Fam α) (R : ℕ → ℕ → Fam α) (t i : ℕ) :=
  F i ∪ (range t).biUnion (R i)

def budget (F : ℕ → Fam α) (R : ℕ → ℕ → Fam α) (n T : ℕ) :=
  ∑ i ∈ range n, ((F i).card + ∑ t ∈ range T, (R i t).card)

lemma nextStage (F : ℕ → Fam α) (R : ℕ → ℕ → Fam α) (t i : ℕ) :
    stage F R (t+1) i = stage F R t i ∪ R i t := by
  simp only [stage,range_add_one,biUnion_insert]
  ac_rfl

lemma Plan.next (d : Plan G F K P R n T) (x : i < n) (y : t < T) :
    R i t = ∅ ∨ Attachment G (stage F R t i) (R i t) (P i) (P (i+1)) := by
  rcases d.reserve i x t y with e|w
  · exact .inl e
  have sub : F i ⊆ stage F R t i := subset_union_left
  refine .inr ⟨w.sub,w.tight,?_,w.meet.trans
    (card_le_card (inter_subset_inter (monoV sub) Subset.rfl)),w.left,w.right⟩
  refine disjoint_union_left.mpr ⟨w.dis,disjoint_left.mpr ?_⟩
  intro e h u
  obtain ⟨s,v,a⟩ := mem_biUnion.mp h
  have l := mem_range.mp v
  exact disjoint_left.mp (d.localDis i x s (by omega) t y l) a u

lemma Plan.exact (d : Plan G F K P R n T) (y : t ≤ T) :
    total (hist (stage F R t) K n) = budget F R n t := by
  rw [histSum]
  apply sum_congr rfl
  intro i m
  induction t with
  | zero => simp [stage]
  | succ t ih =>
    have dis : Disjoint (stage F R t i) (R i t) := by
      rcases d.next (mem_range.mp m) y with e|w
      · simp [e]
      exact w.dis
    rw [nextStage,card_union_of_disjoint dis,ih (by omega),sum_range_succ,add_assoc]

omit [DecidableEq α] in
lemma totalCell (F K : ℕ → Fam α) (x : i < n) :
    (F i).card ≤ total (hist F K n) := by
  rw [histSum]
  exact single_le_sum (f:=fun j => (F j).card) (fun _ _ => Nat.zero_le _) (mem_range.mpr x)

lemma totalStep (F K : ℕ → Fam α) (R : ℕ → ℕ → Fam α) (n t : ℕ) :
    total (hist (stage F R t) K n) ≤ total (hist (stage F R (t+1)) K n) := by
  rw [histSum,histSum]
  apply sum_le_sum
  intro i _
  rw [nextStage]
  exact card_le_card subset_union_left

/-- In a whole round, each old piece is disjoint from all the other kernels.
    One reserve at that position cannot swallow an entire such kernel. -/
lemma staged (a : Adm k G) (d : Plan G F K P R n T) (y : t ≤ T)
    (bound : total (hist (stage F R t) K n) ≤ k) :
    (∀ i < n, Piece G (stage F R t i) (K i) (P i) (P (i+1))) ∧
    Separate (stage F R t) K n := by
  induction t with
  | zero =>
    have eq : stage F R 0 = F := by funext i; simp [stage]
    rw [eq]
    exact ⟨d.pieces,d.distinct⟩
  | succ t ih =>
    have smaller := (totalStep F K R n t).trans bound
    obtain ⟨r,s⟩ := ih (by omega) smaller
    have prev := lemma54 a (asTrail d.pos r s) smaller
    constructor
    · intro i x
      have sz := (totalCell (stage F R (t+1)) K x).trans bound
      rw [nextStage] at sz ⊢
      rcases d.next x y with h|w
      · rw [h,union_empty]
        exact r i x
      exact enlarge a (r i x) w sz
    intro i x j z ne h
    have apart := splitRows prev.separated x z ne
    rw [nextStage] at h
    have l : K i ⊆ R j t := fun e m => (mem_union.mp (h m)).resolve_left
      (disjoint_left.mp apart ((r i x).core m))
    exact (d.short j z t y i x).not_ge (card_le_card l)

/-- In particular no prescribed segment with a total of exactly k is possible.
    Result carries edge disjointness, each exact vertex intersection, and
    both kernel and endpoint conclusions of the original chain lemma. -/
theorem withReserves (a : Adm k G) (d : Plan G F K P R n T)
    (bound : budget F R n T ≤ k) :
    Result k G (hist (stage F R T) K n) (edges (stage F R T) n)
      (P 0) (P n) (K (n-1)) ∧
    (edges (stage F R T) n).card = budget F R n T ∧ budget F R n T < k := by
  have eq := d.exact (le_refl T)
  have sz := eq.le.trans bound
  obtain ⟨r,s⟩ := staged a d (le_refl T) sz
  have v := lemma54 a (asTrail d.pos r s) sz
  exact ⟨v,v.count.trans eq,eq ▸ v.small⟩

end BES.Revision.Chain
end
