module
public import Diamond
@[expose] public section
namespace BES.Tile
open Finset Block Seeds
variable {k : ℕ} {S T A B E : System} {p X e : Finset ℕ}
section

structure Step where
  u : ℕ
  v : ℕ
  x : ℕ
  y : ℕ

def Step.ends (d : Step) : Finset ℕ := {d.u,d.v}
def Step.fresh (d : Step) : Finset ℕ := {d.x,d.y}
def Step.new (d : Step) : System := {insert d.u d.fresh,insert d.v d.fresh}
def Step.room (d : Step) := d.ends ∪ d.fresh

structure Table where
  edges : System
  two : System
  three : System
  four : System

def root : Table := ⟨{{0,1,2}},∅,∅,∅⟩

def Step.extend (d : Step) (S : System) :=
  (S.filter (fun v => d.ends ⊆ v)).image (fun v => v ∪ d.fresh)

def Table.add (t : Table) (d : Step) : Table :=
  ⟨t.edges ∪ d.new,insert d.room t.two,t.three ∪ d.extend t.edges,t.four ∪ d.extend t.two⟩

def Table.ok (t : Table) (k : ℕ) (d : Step) : Bool :=
  decide (d.u ≠ d.v ∧ d.x ≠ d.y ∧ d.ends ⊆ V t.edges ∧ Disjoint (V t.edges) d.fresh ∧
    ∀ v ∈ (if k = 4 then t.two else t.four), ¬ d.ends ⊆ v)

def Table.charge (t : Table) (k : ℕ) :=
  ((t.edges ∪ t.two) ∪ (if k = 6 then t.three else ∅)).biUnion (fun v => v.powersetCard 2)

def Table.check (k n a b : ℕ) (t : Table) : List Step → Bool
  | [] => decide ((V t.edges).card = n ∧ t.edges.card = a ∧ (t.charge k).card = b)
  | d::l => t.ok k d && Table.check k n a b (t.add d) l


end
end BES.Tile
end
