module

public import RomanoffProfile.ErdosSet.Data

@[expose] public section

/-!
# Kernel checks of the mask lists, one prime at a time

`Good q`: the masks listed in `L q` are distinct, every residue `y < q` has its mask listed, each
listed mask occurs for exactly the listed number of residues, and bit `r` of `mask q y` is set
iff `y = 2^r mod q`.
-/

namespace RomanoffProfile.ErdosSet

open Finset

/-- The facts about `L q` used by the reduction. -/
def Good (q : ℕ) : Prop :=
  ((L q).map Prod.fst).Nodup ∧ (∀ y ∈ range q, mask q y ∈ (L q).map Prod.fst) ∧
    (∀ p ∈ L q, #{y ∈ range q | mask q y = p.1} = p.2) ∧
    ∀ y < q, ∀ r < 24, (mask q y).testBit r = decide (y = 2 ^ r % q)

instance : DecidablePred Good := fun q => by unfold Good; infer_instance

theorem good3 : Good 3 := by decide +kernel
theorem good5 : Good 5 := by decide +kernel
theorem good7 : Good 7 := by decide +kernel
theorem good13 : Good 13 := by decide +kernel
theorem good17 : Good 17 := by decide +kernel
theorem good241 : Good 241 := by decide +kernel

end RomanoffProfile.ErdosSet
