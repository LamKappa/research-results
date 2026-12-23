import Candidate.Sheet3_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_18252 : p3_18252.accept 3 ⟨⟨122880000000,128000000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18265 : p3_18265.accept 3 ⟨⟨128000000000,133120000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18252_18276 : f3_18252_18276.accept 3 ⟨⟨122880000000,133120000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_18252 done_p3_18265 (by decide +kernel)
theorem done_p3_18280 : p3_18280.accept 3 ⟨⟨122880000000,128000000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18294 : p3_18294.accept 3 ⟨⟨128000000000,133120000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18280_18313 : f3_18280_18313.accept 3 ⟨⟨122880000000,133120000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_18280 done_p3_18294 (by decide +kernel)
theorem done_f3_18252_18313 : f3_18252_18313.accept 3 ⟨⟨122880000000,133120000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_18252_18276 done_f3_18280_18313 (by decide +kernel)
theorem done_p3_18319 : p3_18319.accept 3 ⟨⟨133120000000,138240000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18339 : p3_18339.accept 3 ⟨⟨138240000000,143360000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18319_18355 : f3_18319_18355.accept 3 ⟨⟨133120000000,143360000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_18319 done_p3_18339 (by decide +kernel)
theorem done_p3_18361 : p3_18361.accept 3 ⟨⟨133120000000,138240000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18376 : p3_18376.accept 3 ⟨⟨133120000000,138240000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18361_18387 : f3_18361_18387.accept 3 ⟨⟨133120000000,138240000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_18361 done_p3_18376 (by decide +kernel)
theorem done_p3_18392 : p3_18392.accept 3 ⟨⟨138240000000,143360000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18361_18410 : f3_18361_18410.accept 3 ⟨⟨133120000000,143360000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_18361_18387 done_p3_18392 (by decide +kernel)
theorem done_f3_18319_18410 : f3_18319_18410.accept 3 ⟨⟨133120000000,143360000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_18319_18355 done_f3_18361_18410 (by decide +kernel)
theorem done_f3_18252_18410 : f3_18252_18410.accept 3 ⟨⟨122880000000,143360000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_18252_18313 done_f3_18319_18410 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
