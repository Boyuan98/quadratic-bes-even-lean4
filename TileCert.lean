module
public import TileData
@[expose] public section
namespace BES.Tile
open Finset Block Seeds
variable {k : ℕ} {S T A B E : System} {p X e : Finset ℕ}
section

def steps4 : List Step := [⟨1,2,3,4⟩,⟨0,2,5,6⟩,⟨0,1,7,8⟩]

def steps6 : List Step := [
  ⟨1,2,3,4⟩,⟨1,2,5,6⟩,⟨0,2,7,8⟩,⟨0,2,9,10⟩,⟨0,1,11,12⟩,⟨0,1,13,14⟩,
  ⟨0,3,15,16⟩,⟨0,3,17,18⟩,⟨0,4,19,20⟩,⟨0,4,21,22⟩,
  ⟨0,5,23,24⟩,⟨0,5,25,26⟩,⟨0,6,27,28⟩,⟨0,6,29,30⟩,
  ⟨1,7,31,32⟩,⟨1,7,33,34⟩,⟨1,8,35,36⟩,⟨1,8,37,38⟩,
  ⟨1,9,39,40⟩,⟨1,9,41,42⟩,⟨1,10,43,44⟩,⟨1,10,45,46⟩,
  ⟨2,11,47,48⟩,⟨2,11,49,50⟩,⟨2,12,51,52⟩,⟨2,12,53,54⟩,
  ⟨2,13,55,56⟩,⟨2,13,57,58⟩,⟨2,14,59,60⟩,⟨2,14,61,62⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem cert4 : root.check 4 9 7 18 steps4 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem cert6 : root.check 6 63 61 165 steps6 = true := by decide +kernel

#print axioms cert4
#print axioms cert6

end
end BES.Tile
end
