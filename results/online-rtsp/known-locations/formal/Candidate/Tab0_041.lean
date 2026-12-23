import Candidate.Sheet0_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_5130 : p0_5130.accept 0 ⟨⟨51200000000,61440000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5146 : p0_5146.accept 0 ⟨⟨51200000000,56320000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5166 : p0_5166.accept 0 ⟨⟨56320000000,61440000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5146_5176 : f0_5146_5176.accept 0 ⟨⟨51200000000,61440000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_5146 done_p0_5166 (by decide +kernel)
theorem done_f0_5130_5176 : f0_5130_5176.accept 0 ⟨⟨51200000000,61440000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_5130 done_f0_5146_5176 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
