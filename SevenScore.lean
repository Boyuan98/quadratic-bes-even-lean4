module
public import SevenCore
@[expose] public section
namespace BES.Seven
open Finset Block Incidence Six GlobalCount Chains TypeA LinkCount Reserve
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B D X Y K F W J H M P Z R L : Fam α} {p q r : Finset α} {i j k : ℕ}

lemma nearExt (a : Clean G) (b : Box G S 3) (x : p ∈ locks S) (n : p ∈ near G) :
    ∃ D, Box G D 2 ∧ Disjoint S D ∧ p ∈ allP D ∧ Box G (S ∪ D) 5 := by
  obtain ⟨D,d,y⟩ := getBox ((nr.mp n).resolve_left (fun h =>
    freeShadow a b x (.inl rfl) ((shOne a.a).mpr h)))
  have dis : Disjoint S D := by
    by_contra bad
    have := card_le_card (forced a.a b d x y (by decide) bad)
    rw [b.c,d.c] at this
    omega
  exact ⟨D,d,dis,y,(Box.add a.a b d dis (by decide) (lock x) y).1⟩

def Three (G : Fam α) (p : Finset α) (S : Fam α) := Box G S 3 ∧ p ∈ locks S
def mark (G : Fam α) (p : Finset α) : Fam α :=
  if h : ∃ S, Three G p S then h.choose else ∅
lemma markEq (a : Clean G) (b : Box G S 3) (x : p ∈ locks S) : mark G p = S := by
  have h : ∃ S, Three G p S := ⟨S,b,x⟩
  rw [mark,dite_eq_left h]
  exact sameLock a h.choose_spec.1 b h.choose_spec.2 (lock x) (.inr rfl)
abbrev Pay (α : Type) := Fam α → Finset α → ℕ
def Fair (ρ : Pay α) :=
  ∀ S : Fam α, (locks S).card = 2 → ∑ p ∈ locks S, ρ S p = 28
variable {ρ : Pay α}
def light (G : Fam α) (p : Finset α) : ℕ :=
  if p ∈ shadow G then 31 else if p ∈ near G then 29 else 0
def price (G : Fam α) (ρ : Pay α) (S : Fam α) (p : Finset α) : ℕ :=
  if p ∈ near G then 2 else if Ext G S 5 then 26 else
  if (locks S).card = 2 then ρ S p else 1
def mid (G : Fam α) (ρ : Pay α) (p : Finset α) : ℕ :=
  if Three G p (mark G p) then price G ρ (mark G p) p else 0
def far (G : Fam α) (p : Finset α) : ℕ := if Long G p then 2 else 0
def score (G : Fam α) (ρ : Pay α) (p : Finset α) := light G p + mid G ρ p + far G p
lemma midEq (a : Clean G) (b : Box G S 3) (x : p ∈ locks S) :
    mid G ρ p = price G ρ S p := by
  rw [mid,markEq a b x,ite_eq_left (show Three G p S from ⟨b,x⟩)]
lemma midSpec (m : mid G ρ p ≠ 0) : Three G p (mark G p) := by
  by_contra n
  simp [mid,n] at m
lemma midBound (f : Fair ρ) : mid G ρ p ≤ 28 := by
  by_cases m : mid G ρ p = 0
  · omega
  have h := (midSpec m).2
  unfold mid price
  split_ifs with _ _ _ e
  all_goals first | omega | exact (single_le_sum (f:=ρ (mark G p)) (fun _ _ => Nat.zero_le _) h).trans (f _ e).le
lemma farSpec (m : far G p ≠ 0) : Long G p := by
  by_contra n
  simp [far,n] at m
lemma farBound : far G p ≤ 2 := by unfold far; split <;> omega

lemma ceiling (a : Clean G) (f : Fair ρ) : score G ρ p ≤ 31 := by
  have b := midBound (G:=G) (p:=p) f
  have c := farBound (G:=G) (p:=p)
  unfold score light
  split_ifs with h n
  · have x : mid G ρ p = 0 := by
      by_contra m
      exact freeShadow a (midSpec m).1 (midSpec m).2 (.inl rfl) h
    have y : far G p = 0 := by
      by_contra m
      obtain ⟨S,s,u,_⟩ := farSpec m
      exact freeShadow a s u (.inr rfl) h
    omega
  · by_cases z : mid G ρ p = 0
    · omega
    obtain ⟨s,u⟩ := midSpec z
    obtain ⟨D,_,_,_,d⟩ := nearExt a s u n
    have t : far G p = 0 := by
      by_contra m
      exact longBan a (farSpec m) s (lock u) (by decide) ⟨_,d,subset_union_left⟩
    rw [midEq a s u,price,ite_eq_left n,t]
  · omega

lemma support (m : score G ρ p ≠ 0) : Witness G p 1 ∨ Witness G p 2 ∨ Witness G p 3 ∨ Witness G p 5 ∨ p ∈ shadow G := by
  by_cases n : p ∈ near G
  · exact (nr.mp n).imp_right Or.inl
  by_cases s : p ∈ shadow G
  · exact .inr (.inr (.inr (.inr s)))
  by_cases z : mid G ρ p = 0
  · obtain ⟨S,t,h,_⟩ := farSpec (show far G p ≠ 0 by simpa [score,light,s,n,z] using m)
    exact .inr (.inr (.inr (.inl (t.wit (lock h)))))
  obtain ⟨b,x⟩ := midSpec z
  exact .inr (.inr (.inl (b.wit (lock x))))

end
end BES.Seven
end
