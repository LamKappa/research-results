import Candidate.Sheet5_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_19034 : p5_19034.accept 5 ⟨⟨40960000000,51200000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19054 : p5_19054.accept 5 ⟨⟨40960000000,51200000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19034_19065 : f5_19034_19065.accept 5 ⟨⟨40960000000,51200000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19034 done_p5_19054 (by decide +kernel)
theorem done_p5_19071 : p5_19071.accept 5 ⟨⟨51200000000,56320000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19089 : p5_19089.accept 5 ⟨⟨56320000000,61440000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19104 : p5_19104.accept 5 ⟨⟨56320000000,61440000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19089_19115 : f5_19089_19115.accept 5 ⟨⟨56320000000,61440000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19089 done_p5_19104 (by decide +kernel)
theorem done_f5_19071_19115 : f5_19071_19115.accept 5 ⟨⟨51200000000,61440000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_19071 done_f5_19089_19115 (by decide +kernel)
theorem done_p5_19119 : p5_19119.accept 5 ⟨⟨51200000000,56320000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19130 : p5_19130.accept 5 ⟨⟨56320000000,61440000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19119_19150 : f5_19119_19150.accept 5 ⟨⟨51200000000,61440000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_19119 done_p5_19130 (by decide +kernel)
theorem done_f5_19071_19150 : f5_19071_19150.accept 5 ⟨⟨51200000000,61440000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_19071_19115 done_f5_19119_19150 (by decide +kernel)
theorem done_f5_19034_19150 : f5_19034_19150.accept 5 ⟨⟨40960000000,61440000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_19034_19065 done_f5_19071_19150 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
