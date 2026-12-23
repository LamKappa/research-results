import Candidate.Sheet4_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_25101 : p4_25101.accept 4 ⟨⟨122880000000,128000000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_25121 : p4_25121.accept 4 ⟨⟨128000000000,133120000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25101_25141 : f4_25101_25141.accept 4 ⟨⟨122880000000,133120000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_25101 done_p4_25121 (by decide +kernel)
theorem done_p4_25148 : p4_25148.accept 4 ⟨⟨122880000000,128000000000⟩,⟨276480000000,281600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_25164 : p4_25164.accept 4 ⟨⟨122880000000,128000000000⟩,⟨281600000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25148_25175 : f4_25148_25175.accept 4 ⟨⟨122880000000,128000000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_25148 done_p4_25164 (by decide +kernel)
theorem done_p4_25178 : p4_25178.accept 4 ⟨⟨128000000000,133120000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25148_25186 : f4_25148_25186.accept 4 ⟨⟨122880000000,133120000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_25148_25175 done_p4_25178 (by decide +kernel)
theorem done_f4_25101_25186 : f4_25101_25186.accept 4 ⟨⟨122880000000,133120000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_25101_25141 done_f4_25148_25186 (by decide +kernel)
theorem done_p4_25193 : p4_25193.accept 4 ⟨⟨133120000000,138240000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_25214 : p4_25214.accept 4 ⟨⟨133120000000,138240000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25193_25225 : f4_25193_25225.accept 4 ⟨⟨133120000000,138240000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_25193 done_p4_25214 (by decide +kernel)
theorem done_p4_25230 : p4_25230.accept 4 ⟨⟨138240000000,143360000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25193_25246 : f4_25193_25246.accept 4 ⟨⟨133120000000,143360000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_25193_25225 done_p4_25230 (by decide +kernel)
theorem done_p4_25252 : p4_25252.accept 4 ⟨⟨133120000000,138240000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_25263 : p4_25263.accept 4 ⟨⟨138240000000,143360000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25252_25275 : f4_25252_25275.accept 4 ⟨⟨133120000000,143360000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_25252 done_p4_25263 (by decide +kernel)
theorem done_f4_25193_25275 : f4_25193_25275.accept 4 ⟨⟨133120000000,143360000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_25193_25246 done_f4_25252_25275 (by decide +kernel)
theorem done_f4_25101_25275 : f4_25101_25275.accept 4 ⟨⟨122880000000,143360000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_25101_25186 done_f4_25193_25275 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
