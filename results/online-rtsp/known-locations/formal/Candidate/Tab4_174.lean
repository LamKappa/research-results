import Candidate.Sheet4_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_22647 : p4_22647.accept 4 ⟨⟨138240000000,140800000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22664 : p4_22664.accept 4 ⟨⟨140800000000,143360000000⟩,⟨235520000000,238080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22679 : p4_22679.accept 4 ⟨⟨140800000000,143360000000⟩,⟨238080000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22664_22696 : f4_22664_22696.accept 4 ⟨⟨140800000000,143360000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_22664 done_p4_22679 (by decide +kernel)
theorem done_f4_22647_22696 : f4_22647_22696.accept 4 ⟨⟨138240000000,143360000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_22647 done_f4_22664_22696 (by decide +kernel)
theorem done_p4_22700 : p4_22700.accept 4 ⟨⟨138240000000,140800000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22712 : p4_22712.accept 4 ⟨⟨140800000000,142080000000⟩,⟨240640000000,241920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22726 : p4_22726.accept 4 ⟨⟨140800000000,142080000000⟩,⟨241920000000,243200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22712_22737 : f4_22712_22737.accept 4 ⟨⟨140800000000,142080000000⟩,⟨240640000000,243200000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_22712 done_p4_22726 (by decide +kernel)
theorem done_p4_22742 : p4_22742.accept 4 ⟨⟨142080000000,143360000000⟩,⟨240640000000,243200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22712_22762 : f4_22712_22762.accept 4 ⟨⟨140800000000,143360000000⟩,⟨240640000000,243200000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_22712_22737 done_p4_22742 (by decide +kernel)
theorem done_p4_22768 : p4_22768.accept 4 ⟨⟨140800000000,142080000000⟩,⟨243200000000,244480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22783 : p4_22783.accept 4 ⟨⟨140800000000,142080000000⟩,⟨244480000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22768_22794 : f4_22768_22794.accept 4 ⟨⟨140800000000,142080000000⟩,⟨243200000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_22768 done_p4_22783 (by decide +kernel)
theorem done_p4_22799 : p4_22799.accept 4 ⟨⟨142080000000,143360000000⟩,⟨243200000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22768_22821 : f4_22768_22821.accept 4 ⟨⟨140800000000,143360000000⟩,⟨243200000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_22768_22794 done_p4_22799 (by decide +kernel)
theorem done_f4_22712_22821 : f4_22712_22821.accept 4 ⟨⟨140800000000,143360000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_22712_22762 done_f4_22768_22821 (by decide +kernel)
theorem done_f4_22700_22821 : f4_22700_22821.accept 4 ⟨⟨138240000000,143360000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_22700 done_f4_22712_22821 (by decide +kernel)
theorem done_f4_22647_22821 : f4_22647_22821.accept 4 ⟨⟨138240000000,143360000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_22647_22696 done_f4_22700_22821 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
