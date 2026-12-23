import Candidate.Offers1

namespace OnlineRTSP.Deterministic

-- d-0-85-115.json, SHA-256 b398f2a3d4ee8247818685c7fb0c3637a8988c1151562cd4094e1cc3d832a7f4
def part2z0 : Delivery :=
  [[0x887049ca88f0e00000000028007042697b3f300000000a000070425f43ac20000002800000704255edc4f000000000000010639e38ded]]

def parcels2 : Delivery := part2z0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem parcelCheck2 : booksValid (requests 0 band2.branch) parcels2 = true := by
  decide +kernel

end OnlineRTSP.Deterministic
