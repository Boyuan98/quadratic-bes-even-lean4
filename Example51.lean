import Paper5
open BES
example {α : Type} [DecidableEq α] {k : ℕ} {G : Fam α}
    (a : Adm k G) (hk : 8 ≤ k) (ev : Even k) :
    3*(pairs G (k/2)).card ≥ 8*G.card + ((pairs G (k/2)) \ pairs G 2).card :=
  Growth.paper51 a hk ev
