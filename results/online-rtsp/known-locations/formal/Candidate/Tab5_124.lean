import Candidate.Sheet5_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_15891 : p5_15891.accept 5 ⟨⟨51200000000,56320000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15906 : p5_15906.accept 5 ⟨⟨51200000000,56320000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15891_15917 : f5_15891_15917.accept 5 ⟨⟨51200000000,56320000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15891 done_p5_15906 (by decide +kernel)
theorem done_p5_15922 : p5_15922.accept 5 ⟨⟨56320000000,61440000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15937 : p5_15937.accept 5 ⟨⟨56320000000,61440000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15922_15948 : f5_15922_15948.accept 5 ⟨⟨56320000000,61440000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15922 done_p5_15937 (by decide +kernel)
theorem done_f5_15891_15948 : f5_15891_15948.accept 5 ⟨⟨51200000000,61440000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_15891_15917 done_f5_15922_15948 (by decide +kernel)
theorem done_p5_15954 : p5_15954.accept 5 ⟨⟨51200000000,56320000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15969 : p5_15969.accept 5 ⟨⟨51200000000,56320000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15954_15980 : f5_15954_15980.accept 5 ⟨⟨51200000000,56320000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15954 done_p5_15969 (by decide +kernel)
theorem done_p5_15985 : p5_15985.accept 5 ⟨⟨56320000000,61440000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16000 : p5_16000.accept 5 ⟨⟨56320000000,61440000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15985_16011 : f5_15985_16011.accept 5 ⟨⟨56320000000,61440000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15985 done_p5_16000 (by decide +kernel)
theorem done_f5_15954_16011 : f5_15954_16011.accept 5 ⟨⟨51200000000,61440000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_15954_15980 done_f5_15985_16011 (by decide +kernel)
theorem done_f5_15891_16011 : f5_15891_16011.accept 5 ⟨⟨51200000000,61440000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_15891_15948 done_f5_15954_16011 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
