import Init

namespace Toy

noncomputable def witness : Type :=
  Classical.choice (show Nonempty Type from ⟨Nat⟩)

inductive Sample where
  | empty
  | data (x : witness)

#print axioms witness
#print axioms Sample
#print axioms Sample.empty
#print axioms Sample.data

end Toy
