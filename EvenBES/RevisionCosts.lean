module
public import Paper
@[expose] public section
/-!
Arithmetic checks for the two choices of weights in Sections 7–11.
The local inequalities below *take as input* the structural exclusions
proved in the revised paper. They do not assume, or prove by themselves,
the existence of the decomposition or the assigned weights.
-/
namespace BES.Revision.Cost

-- On a non-simple root d counts primaries and h counts secondaries.
theorem seven (d h : ℕ) (hd : d ≤ 3) (hh : h ≤ 2*d) (ns : d ≠ 1 ∨ h ≠ 0) :
    92*(1+2*d+2*h) ≤
      31*(3+5*d+6*h) + 26*(2*d-h) +
        (if 3 ≤ d+h then 2*(6*h+4*d.choose 2) else 0) := by
  interval_cases d <;> norm_num <;> first | omega | (split_ifs <;> omega)

/-- The two ingredients of Lemma 8.2. -/
theorem near (j a z : ℕ) (shadow : 2*j+a ≤ z) (forest : 3*j+1 ≤ a+z) :
    5*j+1 ≤ 2*z ∧ (j=4 → 11 ≤ z) ∧ (j=6 → 16 ≤ z) := by omega

/-- Counts at a four-edge block. b is x+y. r counts incident links,
    z their retained ends and t their incoming transfers. m counts assigned
    marks of three-edge components, e counts extendible gaps, u is the
    indicator of a paired block. A long pair on the block is included in
    l even if its cost is assigned elsewhere. -/
structure Four (u s x y z t r m e l v : ℕ) : Prop where
  pair : u ≤ 1
  shadow : s ≤ 1
  slots : x+y+z ≤ 4
  endHere : z ≤ r
  endThere : t ≤ r
  marks : m+z+x+y+s ≤ 15
  two : x+y = 2 → s = 1 → y = 0
  many : 3 ≤ x+y → s+y ≤ 1
  active : 1 ≤ r+m+e → l+v = 0
  extend : 1 ≤ e → r+m+e ≤ 1
  quiet : (1 ≤ l+v ∨ (u = 1 ∧ 1 ≤ r+m+e)) → s = 0 ∧ (2 ≤ x+y → y = 0)
  more : 2 ≤ r+m+e → y+t+s+u ≤ 1

/-- Case I. Doubling keeps the half payment for a neighbour integral. -/
theorem fourI {u s x y z t r m e l : ℕ} (d : Four u s x y z t r m e l 0)
    (count : l ≤ 15) :
    2*(31*(s+y) + (if l=0 then 10 else 12)*x + 14*(z+t) + m + 26*e + 2*l)
      + 31*u ≤ 194 := by
  rcases d with ⟨pu,sh,sl,zh,tt,mk,two,many,active,ext,quiet,more⟩
  by_cases act : r+m+e = 0
  · by_cases hl : l=0
    · rw [ite_eq_left hl]
      omega
    have c := quiet (.inl (by omega))
    rw [ite_eq_right hl]
    omega
  have nz := active (by omega)
  rw [ite_eq_left (by omega : l=0)]
  by_cases num : 2 ≤ r+m+e
  · have c := more num
    omega
  by_cases mate : u=1
  · have c := quiet (.inr ⟨mate,by omega⟩)
    omega
  by_cases big : 3 ≤ x+y
  · have c := many big
    omega
  omega

/-- Case II. v counts additional pairs. The last premise is the
    24-to-36 exclusion when x=4, s=e=1. -/
theorem fourII {u s x y z t r e l v : ℕ} (d : Four u s x y z t r 0 e l v)
    (long : l ≤ 5) (extra : v ≤ 15) (exclusive : 1 ≤ v → l = 0)
    (nested : x=4 → s=1 → e=0) :
    150*(s+y)+50*x+75*(z+t)+150*e+30*l+3*v+75*u ≤ 450 := by
  rcases d with ⟨pu,sh,sl,zh,tt,mk,two,many,active,ext,quiet,more⟩
  by_cases act : r+0+e = 0
  · by_cases light : 1 ≤ l+v
    · have c := quiet (.inl light)
      omega
    omega
  have nz := active (by omega)
  by_cases num : 2 ≤ r+0+e
  · have c := more num
    omega
  by_cases mate : u=1
  · have c := quiet (.inr ⟨mate,by omega⟩)
    omega
  by_cases big : 3 ≤ x+y
  · have c := many big
    omega
  omega

/-- At a six-edge block b is the total number of contacts. The block
    pays in full at y contacts and partially at x, of which r carry a
    long-pair contribution. s,d,c count shadow, two-edge and three-edge
    charges. The last two columns count long and additional contributions. -/
structure Six (b x y r s d c l v : ℕ) : Prop where
  shadow : s ≤ 5
  two : d ≤ 2
  three : c ≤ 1
  partialPay : x ≤ 12
  marked : r ≤ x
  covering : l+x ≤ 28+r
  seen : 0 < s → l = 0
  someContact : 1 ≤ b → s ≤ 1 ∧ d = 0
  few : b ≤ 2 → x = 0 ∧ y = b
  many : 3 ≤ b → s+y ≤ 1 ∧ (0 < y → l = 0)
  additional : 0 < v → l+c = 0

theorem sixI {b x y r s d c l : ℕ} (o : Six b x y r s d c l 0) :
    31*(s+d+y)+28*c+19*r+21*(x-r)+2*l ≤ 316 := by
  rcases o with ⟨sh,two,three,xmax,rmax,cover,seen,contact,few,many,extra⟩
  by_cases h : b ≤ 2
  · have u := few h
    omega
  have u := many (by omega)
  have w := contact (by omega)
  omega

theorem sixII {b x y r s d c l v : ℕ} (o : Six b x y r s d c l v)
    (vm : v ≤ 28) (lm : l ≤ 28) (nested : 3 ≤ b → l ≤ 3) :
    150*(s+d+y)+150*c+100*x+30*l+3*v ≤ 1500 := by
  rcases o with ⟨sh,two,three,xmax,rmax,cover,seen,contact,few,many,extra⟩
  by_cases h : b ≤ 2
  · have u := few h
    omega
  have u := many (by omega)
  have w := contact (by omega)
  have j := nested (by omega)
  omega

theorem gains :
    15*31 = 4*92 + 97 ∧ 28*31 = 6*92 + 316 ∧
    15*150 = 4*450 + 450 ∧ 28*150 = 6*450 + 1500 := by decide

end BES.Revision.Cost
end
