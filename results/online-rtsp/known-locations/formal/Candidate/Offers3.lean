import Candidate.Offers2

namespace OnlineRTSP.Deterministic

-- d-0-115-155.json, SHA-256 c69cec6e7b41651cd5fc1fb5dd18fbe99409d8379cf370d249544ac4e9d56453
def part3z0 : Delivery :=
  [[0x80704ac4605150000000002600700de65384400000000022007039119144f00000000a00007040cc54a8900000028000007040cc5786700000000000001061327d368]]

def parcels3 : Delivery := part3z0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem parcelCheck3 : booksValid (requests 0 band3.branch) parcels3 = true := by
  decide +kernel

end OnlineRTSP.Deterministic
