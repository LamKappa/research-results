import Candidate.Offers16

namespace OnlineRTSP.Deterministic

-- d-1-400-450.json, SHA-256 5e42e571549bbe02b84366d48cea3cc7ac290eb30067b527345578c2a5e9c96e
def part17z0 : Delivery :=
  [[0x405d21dba000000004002800903e16926ab00000040a0000903e16926ab0000002800000703e16926ab0000000000000105d21dba00,
   0x200000f04a2a318830000000000000504a2a318830000000002800703171765ad0000000098000703325ed31d0000002800000703171765ad0000000000000104a2a31883]]

def parcels17 : Delivery := part17z0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem parcelCheck17 : booksValid (requests 1 band17.branch) parcels17 = true := by
  decide +kernel

end OnlineRTSP.Deterministic
