import Candidate.Sheet4_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_21277 : p4_21277.accept 4 ⟨⟨122880000000,128000000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21292 : p4_21292.accept 4 ⟨⟨122880000000,128000000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21277_21303 : f4_21277_21303.accept 4 ⟨⟨122880000000,128000000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_21277 done_p4_21292 (by decide +kernel)
theorem done_p4_21308 : p4_21308.accept 4 ⟨⟨128000000000,133120000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21333 : p4_21333.accept 4 ⟨⟨128000000000,133120000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21308_21352 : f4_21308_21352.accept 4 ⟨⟨128000000000,133120000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_21308 done_p4_21333 (by decide +kernel)
theorem done_f4_21277_21352 : f4_21277_21352.accept 4 ⟨⟨122880000000,133120000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_21277_21303 done_f4_21308_21352 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
