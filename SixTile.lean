module
public import SixForest
@[expose] public section
namespace BES.Six
open Finset Block Chains Reserve TypeA TypeB Incidence Growth GlobalCount Charge LinkCount
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}
variable {C I L : Finset (Fam α)} {M P U Z H E : Fam α}

structure Record3 (G K : Fam α) (p : Finset α) : Prop where
  ker : Kernel G K
  sub : K ⊆ G
  tight : Tight K
  size : K.card = 3
  pc : p.card = 2
  pin : p ⊆ V K
  force : Forces K p K

lemma unique3 (a : Adm k G) (hk : 12 ≤ k) (no : NoSix G)
    (x : Record3 G K p) (y : Record3 G J p) : K = J := by
  by_contra n
  have c := x.size
  have d := y.size
  have sep := exclude a x.sub y.sub x.tight y.tight x.pin y.pin x.force
    (fun u => n (eq_of_subset_of_card_le u (by omega))) (by omega)
  have h := card_le_card (subset_inter x.pin y.pin)
  rw [x.pc] at h
  exact no _ (union_subset x.sub y.sub) (glue a x.sub y.sub x.tight y.tight sep
    (by omega) h).1 (by rw [card_union_of_disjoint sep,c,d])

lemma far (a : Adm k G) (hk : 12 ≤ k) (no : NoSix G)
    (s : F ⊆ A) (u : A ⊆ G) (t : Tight F) (z : Tight A)
    (c : F.card = 4) (ac : A.card = 5 ∨ A.card = 7) (v : p ⊆ V F)
    (f : Forces A p F) (ex : A.card = 7 → p ∉ shadow G) : p ∉ near G := by
  intro bad
  have aux : ∀ X Y : Fam α, X ⊆ G → Tight X → p ⊆ V X → Forces X p F →
      Y ⊆ G → Tight Y → p ⊆ V Y → Y.card ≤ 2 → X.card+Y.card = 6 → False := by
    intro X Y sub tx i h sy ty j l e
    have d := exclude a sub sy tx ty i j h (fun m => by have := card_le_card m;omega) (by omega)
    have b := card_le_card (subset_inter i j)
    rw [(nv bad).2] at b
    exact no _ (union_subset sub sy) (glue a sub sy tx ty d (by omega) b).1
      (by rw [card_union_of_disjoint d,e])
  rcases nr.mp bad with ⟨pc,Y,h,w,b,j⟩|⟨_,Y,h,w,b,j⟩
  · rcases ac with g|g
    · exact aux A Y u z (v.trans (monoV s)) f h w j (by omega) (by omega)
    obtain ⟨e,rfl⟩ := card_eq_one.mp b
    rw [singleV] at j
    exact ex g (sh.mpr ⟨pc,e,singleton_subset_iff.mp h,j⟩)
  exact aux F Y (s.trans u) t v (fun X l => f X (l.trans s)) h w j (by omega) (by omega)

lemma build (a : Adm k G) (hk : 12 ≤ k) (no : NoSix G) (ker : Kernel G K)
    (sub : K ⊆ F) (so : Sole G F K) (c : F.card = 4) (j : Joint G F W p k)
    (size : W.card = 1 ∨ W.card = 3) (mc : 3 ≤ M.card)
    (m : ∀ q ∈ M, Mark F F F q ∧ q ≠ p ∧ (W.card = 3 → q ∉ shadow G)) :
    Rich G K := by
  obtain ⟨C,l,b⟩ := exists_subset_card_eq mc
  have w := card_union_of_disjoint j.dis
  have z := (glue a j.left j.right j.s j.t j.dis (by omega) (by rw [j.eq,j.pc])).1
  have u := union_subset j.left j.right
  have ac : (F ∪ W).card = 5 ∨ (F ∪ W).card = 7 := by omega
  refine ⟨F,F ∪ W,C,ker,sub,so,subset_union_left,u,j.s,z,c,ac,b,?_⟩
  intro q r
  obtain ⟨⟨pc,v,f⟩,d,ex⟩ := m q (l r)
  have g := j.preserve a v (fun y => d (j.only v y pc)) f
  exact ⟨pc,v,far a hk no subset_union_left u j.s z c ac v g (fun e => ex (by omega)),g⟩

lemma activeRich (a : Adm k G) (hk : 12 ≤ k) (no : NoSix G)
    (l : Link G B D X Y p) (act : Active G (X ∪ Y))
    (init : Initial G (X ∪ Y) F) (sub : X ∪ Y ⊆ F) (u : F ⊆ G) (t : Tight F)
    (c : F.card = 4) (so : Sole G F (X ∪ Y)) (mc : 3 ≤ M.card)
    (m : ∀ q ∈ M, Mark F F F q) : Rich G (X ∪ Y) := by
  obtain ⟨B',D',X',Y',p',E,h,eq,r,eb,ed⟩ := act
  have i : Initial G (X' ∪ Y') F := eq ▸ init
  obtain ⟨W,q,w,_⟩ := lemma53 a (by omega) h r eb ed i
  have bound := card_union_of_disjoint w.sep
  have small := w.shape.imp And.left And.left
  have d := no _ (union_subset u w.sub) w.full
  have one : W.card = 1 := by omega
  have j : Joint G F W q k := ⟨u,w.sub,t,w.tight,w.sep,by omega,w.pc,by rw [inter_comm,w.meets]⟩
  have cov := (w.shape.resolve_right (by omega)).2
  rw [← eq] at cov
  apply build a hk no ⟨B,D,X,Y,p,l,rfl⟩ sub so c j (.inl one) mc
  intro x hx
  have y := m x hx
  exact ⟨y,fun e => noShort y.2.2 (by omega)
    (e.symm ▸ shNear (tripleSub a u) (shadowMono sub cov)),by omega⟩

lemma attachEdge (a : Adm k G) (hk : 12 ≤ k) (s : F ⊆ G) (t : Tight F) (c : F.card ≤ 4)
    (v : p ⊆ V F) (out : p ∉ shadow F) (n : p ∈ shadow G) :
    ∃ e, Joint G F {e} p k ∧ p ⊆ e := by
  obtain ⟨pc,e,u,h⟩ := sh.mp n
  have ne : e ∉ F := fun y => out (sh.mpr ⟨pc,e,y,h⟩)
  exact ⟨e,joint a t (singleT (a.1 _ u)) s (singleton_subset_iff.mpr u)
    (by simpa using ne) (by rw [card_singleton];omega) pc v (by rwa [singleV]),h⟩

end BES.Six
end
