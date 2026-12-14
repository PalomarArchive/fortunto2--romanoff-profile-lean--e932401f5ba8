module

public import RomanoffProfile.ErdosSet.Data

@[expose] public section

namespace RomanoffProfile.ErdosSet

/-- Kernel check of one of the chunks of the generating number (masks of 3 and 5 fixed). -/
theorem chunk08 : tail 11184810 =
    41454875823653943205589628645968876008767264538283179644678114174867355848422114365225828352 := by
  decide +kernel

end RomanoffProfile.ErdosSet
