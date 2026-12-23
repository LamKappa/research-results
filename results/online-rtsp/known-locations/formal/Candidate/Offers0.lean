import Candidate.Witness

namespace OnlineRTSP.Deterministic

-- d-0-0-55.json, SHA-256 6ad804446dc4947c5b3fc132361736d373104ec296c75f73c0037d7542350dd8
def part0z0 : Delivery :=
  [[0x2800008801b956d3760000002800200801b956d376000000281800080060d66e44000000000007870485c3fc7e0000000002800703c4cdfd1300000000a0000703c9d50a2a0000000000000201a345af4a0000000000000105bd461fca]]

def parcels0 : Delivery := part0z0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem parcelCheck0 : booksValid (requests 0 band0.branch) parcels0 = true := by
  decide +kernel

end OnlineRTSP.Deterministic
