module
public import TypeB
@[expose] public section
namespace BES.TypeB
open Finset Chains Block TypeA
variable {α ι : Type} [DecidableEq α] {G S T K : Fam α} {p q : Finset α}
  {k : ℕ} {R : Finset (Fam α)}

lemma split {b c n : ℕ} {f g : Prop} (bp : 0 < b) (cp : 0 < c)
    (be : ¬f → b % 2 = 0) (ce : ¬g → c % 2 = 0)
    (l : n ≤ b+c) (h : n%2 = 0 ∨ f ∨ g) :
    ∃ i j : ℕ, i ≤ b ∧ j ≤ c ∧ i+j = n ∧ (i%2 = 0 ∨ f) ∧ (j%2 = 0 ∨ g) := by
  by_cases x : f
  · by_cases y : g
    · exact ⟨min b n,n-min b n,by omega,by omega,by omega,.inr x,.inr y⟩
    have z := ce y
    by_cases w : c ≤ n
    · exact ⟨n-c,c,by omega,by omega,by omega,.inr x,.inl z⟩
    exact ⟨n%2,n-n%2,by omega,by omega,by omega,.inr x,.inl (by omega)⟩
  have z := be x
  by_cases w : b ≤ n
  · refine ⟨b,n-b,by omega,by omega,by omega,.inl z,?_⟩
    rcases h with u|u|u
    · left;omega
    · contradiction
    · exact .inr u
  refine ⟨n-n%2,n%2,by omega,by omega,by omega,.inl (by omega),?_⟩
  rcases h with u|u|u
  · left;omega
  · contradiction
  · exact .inr u

lemma evenMass (r : Stock G T R) (h : ¬ single R) : mass R % 2 = 0 := by
  have e : mass R = R.card * 2 := by
    unfold mass
    rw [sum_congr (s₂ := R) (g := fun _ => 2) rfl
      (fun W m => (r.small W m).resolve_left (fun c => h ⟨W,m,c⟩))]
    simp
  omega

structure Marks (G : Fam α) (k : ℕ) (I : Finset ι) (F K M : ι → Fam α)
    (W : ι → Finset (Fam α)) : Prop where
  size : ∀ i ∈ I, 4 ≤ (F i).card ∧ 2*(F i).card ≤ k
  inj : ∀ i ∈ I, ∀ j ∈ I, K i ⊆ F j → i = j
  pair : ∀ i ∈ I, (M i).card = 2
  far : ∀ i ∈ I, ∀ p ∈ M i, p ∉ near G
  piece : ∀ i ∈ I, ∀ p ∈ M i, ∀ q ∈ M i, p ≠ q → Piece G (F i) (K i) p q
  reserve : ∀ i ∈ I, Stock G (F i) (W i)
  cap : ∀ i ∈ I, 1 ≤ mass (W i) ∧ (5 ≤ (F i).card → (F i).card ≤ mass (W i)+2)
  parity : ∀ i ∈ I, ¬ single (W i) → (F i).card % 2 = 0

def Reach (G S : Fam α) (p : Finset α) (K : Fam α) (k b : ℕ) (f : Prop) : Prop :=
  ∀ n ≤ b, (n%2 = 0 ∨ f) → S.card+n ≤ k → ∃ A, Aug G S p K A ∧ A.card = S.card+n

def Run (G : Fam α) (k L : ℕ) (J : Finset ι) (K M : ι → Fam α) (S : Fam α) : Prop :=
  ∃ j ∈ J, ∃ p ∈ M j, ∃ b : ℕ, ∃ f : Prop,
    p ⊆ V S ∧ K j ⊆ S ∧ (K j).Nonempty ∧ S.card ≤ k ∧ L ≤ S.card ∧
    1 ≤ b ∧ (5 ≤ L → L ≤ b+2) ∧ (L < S.card → (L = 4 → 2 ≤ b) ∧ (5 ≤ L → L ≤ b+1)) ∧
    (L = 4 → S.card%2 = 0) ∧ (¬f → b%2 = 0 ∧ S.card%2 = 0) ∧ Reach G S p (K j) k b f


set_option maxHeartbeats 1200000 in
theorem forestB {I : Finset ι} {F K M : ι → Fam α} {W : ι → Finset (Fam α)}
    (a : Adm k G) (ev : Even k) (d : Marks G k I F K M W) : Forest I M := by
  classical
  intro J sub ne core
  obtain ⟨i,hi,mx⟩ := exists_max_image J (fun j => (F j).card) ne
  let L := (F i).card
  have lo : 4 ≤ L := (d.size i (sub hi)).1
  have hiL : 2*L ≤ k := (d.size i (sub hi)).2
  have seed : ∃ S ⊆ G, Run G k L J K M S := by
    obtain ⟨p,q,neq,e⟩ := card_eq_two.mp (d.pair i (sub hi))
    have l : p ∈ M i := by simp [e]
    have r : q ∈ M i := by simp [e]
    have t := d.piece i (sub hi) q r p l neq.symm
    have w := d.reserve i (sub hi)
    have b := d.cap i (sub hi)
    refine ⟨F i,t.sub,i,hi,p,l,mass (W i),single (W i),t.qin,t.core,t.kt.1,
      show L ≤ k by omega,le_rfl,b.1,b.2,fun z => False.elim (lt_irrefl _ z),
      show L = 4 → L%2 = 0 by omega,
      fun h => ⟨evenMass w h,d.parity i (sub hi) h⟩,?_⟩
    intro n hn par bound
    have u := d.piece i (sub hi) p l q r neq
    obtain ⟨A,x,_,y⟩ := options a u w (d.far i (sub hi) p l) (d.far i (sub hi) q r)
      n hn par bound
    exact ⟨A,x,y⟩
  obtain ⟨S,hs,run,maxi⟩ := largest _ seed
  obtain ⟨j,hj,p,m,b,f,pin,kj,nj,c,sz,pos,base,big,four,par,reach⟩ := run
  obtain ⟨A,u,v⟩ := reach 0 (by omega) (.inl rfl) (by omega)
  have eq := eq_of_subset_of_card_le u.old (by omega)
  subst A
  obtain ⟨l,hl,neq,m'⟩ := core j hj p m
  obtain ⟨q,hq,diff⟩ := two (d.pair l (sub hl)) p
  have t := d.piece l (sub hl) p m' q hq diff
  have low := (d.size l (sub hl)).1
  have high : (F l).card ≤ L := mx l hl
  have w := d.reserve l (sub hl)
  have cap := (d.cap l (sub hl)).1
  by_cases fits : S.card + (F l).card ≤ k
  · have out : ¬ K j ⊆ F l := fun h => neq (d.inj j (sub hj) l (sub hl) h).symm
    have dis := exclude a hs t.sub u.tight t.tight pin t.pin u.force out fits
    have size := card_union_of_disjoint dis
    have more : Run G k L J K M (S ∪ F l) := by
      refine ⟨l,hl,q,hq,b+mass (W l),f ∨ single (W l),t.qin.trans (monoV subset_union_right),
        t.core.trans subset_union_right,t.kt.1,by omega,by omega,by omega,by omega,
        by omega,by omega,?_,?_⟩
      · intro h
        have y := par (fun g => h (.inl g))
        have z : ¬ single (W l) := fun g => h (.inr g)
        have z1 := evenMass w z
        have z2 := d.parity l (sub hl) z
        omega
      intro n hn ok bound
      obtain ⟨r,s,rb,sb,sum,pr,ps⟩ := split pos cap (fun h => (par h).1) (evenMass w) hn ok
      obtain ⟨X,x,cx⟩ := reach r rb pr (by omega)
      obtain ⟨Y,y,h,cy⟩ := options a t w (d.far l (sub hl) p m') (d.far l (sub hl) q hq)
        s sb ps (by omega)
      obtain ⟨sep,aug,_⟩ := merge a pin kj nj t dis x y h (by omega)
      exact ⟨_,aug,by rw [card_union_of_disjoint sep]; omega⟩
    have contradiction' := maxi _ (union_subset hs t.sub) more
    omega
  have gap : L < S.card := by omega
  have improved := big gap
  obtain ⟨z,hz⟩ := ev
  have last : k-S.card ≤ b := by omega
  have parity : (k-S.card)%2 = 0 ∨ f := by
    by_cases yes : f
    · exact .inr yes
    have even := (par yes).2
    left;omega
  obtain ⟨X,x,cx⟩ := reach _ last parity (by omega)
  have bad := (a.2 _ x.sub x.tight.1 (by omega)).2 (by omega)
  have tight := x.tight.2
  omega
#print axioms forestB
end BES.TypeB
end
