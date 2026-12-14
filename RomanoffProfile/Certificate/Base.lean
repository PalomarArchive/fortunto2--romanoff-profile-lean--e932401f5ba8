module

public import RomanoffProfile.Certificate.Core

@[expose] public section

namespace RomanoffProfile.Cert

/-- (q, ord_q 2, factorization of ord) for the 24 base primes. -/
def baseCert : List Entry := [
  (3, 2, [(2, 1)]),
  (7, 3, [(3, 1)]),
  (5, 4, [(2, 2)]),
  (13, 12, [(2, 2), (3, 1)]),
  (37, 36, [(2, 2), (3, 2)]),
  (109, 36, [(2, 2), (3, 2)]),
  (19, 18, [(2, 1), (3, 2)]),
  (73, 9, [(3, 2)]),
  (31, 5, [(5, 1)]),
  (11, 10, [(2, 1), (5, 1)]),
  (41, 20, [(2, 2), (5, 1)]),
  (61, 60, [(2, 2), (3, 1), (5, 1)]),
  (151, 15, [(3, 1), (5, 1)]),
  (17, 8, [(2, 3)]),
  (257, 16, [(2, 4)]),
  (97, 48, [(2, 4), (3, 1)]),
  (241, 24, [(2, 3), (3, 1)]),
  (29, 28, [(2, 2), (7, 1)]),
  (113, 28, [(2, 2), (7, 1)]),
  (43, 14, [(2, 1), (7, 1)]),
  (127, 7, [(7, 1)]),
  (8191, 13, [(13, 1)]),
  (53, 52, [(2, 2), (13, 1)]),
  (157, 52, [(2, 2), (13, 1)])]

theorem base_ok : checkAll baseCert = true := by
  decide +kernel

theorem base_spec : AllSpec baseCert :=
  checkAll_sound base_ok

end RomanoffProfile.Cert
