import Candidate.Sheet4_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_11322 : p4_11322.accept 4 ⟨⟨71680000000,76800000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11349 : p4_11349.accept 4 ⟨⟨71680000000,74240000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11370 : p4_11370.accept 4 ⟨⟨74240000000,76800000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11349_11371 : f4_11349_11371.accept 4 ⟨⟨71680000000,76800000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_11349 done_p4_11370 (by decide +kernel)
theorem done_f4_11322_11371 : f4_11322_11371.accept 4 ⟨⟨71680000000,76800000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_11322 done_f4_11349_11371 (by decide +kernel)
theorem done_p4_11375 : p4_11375.accept 4 ⟨⟨76800000000,81920000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11322_11388 : f4_11322_11388.accept 4 ⟨⟨71680000000,81920000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_11322_11371 done_p4_11375 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
