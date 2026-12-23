import Candidate.Sheet2_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_8222 : p2_8222.accept 2 ⟨⟨122880000000,128000000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8239 : p2_8239.accept 2 ⟨⟨128000000000,133120000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8222_8248 : f2_8222_8248.accept 2 ⟨⟨122880000000,133120000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_8222 done_p2_8239 (by decide +kernel)
theorem done_p2_8254 : p2_8254.accept 2 ⟨⟨122880000000,128000000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8276 : p2_8276.accept 2 ⟨⟨128000000000,133120000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8254_8291 : f2_8254_8291.accept 2 ⟨⟨122880000000,133120000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_8254 done_p2_8276 (by decide +kernel)
theorem done_f2_8222_8291 : f2_8222_8291.accept 2 ⟨⟨122880000000,133120000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_8222_8248 done_f2_8254_8291 (by decide +kernel)
theorem done_p2_8296 : p2_8296.accept 2 ⟨⟨133120000000,143360000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8222_8310 : f2_8222_8310.accept 2 ⟨⟨122880000000,143360000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_8222_8291 done_p2_8296 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
