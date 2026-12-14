module

public import RomanoffProfile.ErdosSet.Data

@[expose] public section

namespace RomanoffProfile.ErdosSet

/-- Kernel check of one of the chunks of the generating number (masks of 3 and 5 fixed). -/
theorem chunk07 : tail 14540253 =
    3144405077778051322307634302594045110179741040652 := by
  decide +kernel

end RomanoffProfile.ErdosSet
