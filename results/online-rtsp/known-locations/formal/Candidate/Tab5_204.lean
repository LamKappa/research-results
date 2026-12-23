import Candidate.Sheet5_14
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_25716 : p5_25716.accept 5 ⟨⟨122880000000,128000000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25743 : p5_25743.accept 5 ⟨⟨128000000000,133120000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25758 : p5_25758.accept 5 ⟨⟨128000000000,133120000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25743_25769 : f5_25743_25769.accept 5 ⟨⟨128000000000,133120000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25743 done_p5_25758 (by decide +kernel)
theorem done_f5_25716_25769 : f5_25716_25769.accept 5 ⟨⟨122880000000,133120000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_25716 done_f5_25743_25769 (by decide +kernel)
theorem done_p5_25774 : p5_25774.accept 5 ⟨⟨122880000000,128000000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25790 : p5_25790.accept 5 ⟨⟨128000000000,133120000000⟩,⟨276480000000,281600000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25805 : p5_25805.accept 5 ⟨⟨128000000000,133120000000⟩,⟨281600000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25790_25816 : f5_25790_25816.accept 5 ⟨⟨128000000000,133120000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25790 done_p5_25805 (by decide +kernel)
theorem done_f5_25774_25816 : f5_25774_25816.accept 5 ⟨⟨122880000000,133120000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_25774 done_f5_25790_25816 (by decide +kernel)
theorem done_f5_25716_25816 : f5_25716_25816.accept 5 ⟨⟨122880000000,133120000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_25716_25769 done_f5_25774_25816 (by decide +kernel)
theorem done_p5_25823 : p5_25823.accept 5 ⟨⟨133120000000,143360000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25848 : p5_25848.accept 5 ⟨⟨133120000000,138240000000⟩,⟨276480000000,281600000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25863 : p5_25863.accept 5 ⟨⟨133120000000,138240000000⟩,⟨281600000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25848_25874 : f5_25848_25874.accept 5 ⟨⟨133120000000,138240000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25848 done_p5_25863 (by decide +kernel)
theorem done_p5_25875 : p5_25875.accept 5 ⟨⟨138240000000,143360000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25848_25875 : f5_25848_25875.accept 5 ⟨⟨133120000000,143360000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_25848_25874 done_p5_25875 (by decide +kernel)
theorem done_f5_25823_25875 : f5_25823_25875.accept 5 ⟨⟨133120000000,143360000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25823 done_f5_25848_25875 (by decide +kernel)
theorem done_f5_25716_25875 : f5_25716_25875.accept 5 ⟨⟨122880000000,143360000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_25716_25816 done_f5_25823_25875 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
