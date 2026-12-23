import Candidate.Offers0

namespace OnlineRTSP.Deterministic

-- d-0-55-85.json, SHA-256 ab5fc8e1f612c24c9b00bf82cd6a1774698a2ac5701181d5c1f7e81b556cbdb9
def part1z0 : Delivery :=
  [[0x2800008801ec8665d40000002800200801ec8665d40000000000088704344220e20000000002800703c8a1ea6500000000a0000703d90ccba70000000000000201d3e613f00000000000000105c593317b]]

def parcels1 : Delivery := part1z0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem parcelCheck1 : booksValid (requests 0 band1.branch) parcels1 = true := by
  decide +kernel

end OnlineRTSP.Deterministic
