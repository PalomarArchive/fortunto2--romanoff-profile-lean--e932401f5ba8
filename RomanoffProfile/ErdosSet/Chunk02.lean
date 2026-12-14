module

public import RomanoffProfile.ErdosSet.Data

@[expose] public section

namespace RomanoffProfile.ErdosSet

/-- Kernel check of one of the chunks of the generating number (masks of 3 and 5 fixed). -/
theorem chunk02 : tail 2236962 =
    435286962713643786281259894172926299336510347159586424882099269268091560777290780474579769054636716110719822980297606406402550689431552 := by
  decide +kernel

end RomanoffProfile.ErdosSet
