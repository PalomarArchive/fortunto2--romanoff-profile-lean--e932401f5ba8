module

public import RomanoffProfile.ErdosSet.Data

@[expose] public section

namespace RomanoffProfile.ErdosSet

/-- Kernel check of one of the chunks of the generating number (masks of 3 and 5 fixed). -/
theorem chunk00 : tail 0 =
    1932145109045098935345674031177193065232465314037136427133669608304435721099215604235998644930495486005675179452453970641890416646854112875410285543486630883449963633835352522752 := by
  decide +kernel

end RomanoffProfile.ErdosSet
