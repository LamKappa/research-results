import Candidate.Sheet0_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_9532 : p0_9532.accept 0 ⟨⟨158720000000,160000000000⟩,⟨5120000000,6400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9535 : p0_9535.accept 0 ⟨⟨160000000000,161280000000⟩,⟨5120000000,5760000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9558 : p0_9558.accept 0 ⟨⟨160000000000,160640000000⟩,⟨5760000000,6400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9563 : p0_9563.accept 0 ⟨⟨160640000000,161280000000⟩,⟨5760000000,6080000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9588 : p0_9588.accept 0 ⟨⟨160640000000,161280000000⟩,⟨6080000000,6400000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9563_9597 : f0_9563_9597.accept 0 ⟨⟨160640000000,161280000000⟩,⟨5760000000,6400000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_9563 done_p0_9588 (by decide +kernel)
theorem done_f0_9558_9597 : f0_9558_9597.accept 0 ⟨⟨160000000000,161280000000⟩,⟨5760000000,6400000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9558 done_f0_9563_9597 (by decide +kernel)
theorem done_f0_9535_9597 : f0_9535_9597.accept 0 ⟨⟨160000000000,161280000000⟩,⟨5120000000,6400000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_9535 done_f0_9558_9597 (by decide +kernel)
theorem done_f0_9532_9597 : f0_9532_9597.accept 0 ⟨⟨158720000000,161280000000⟩,⟨5120000000,6400000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9532 done_f0_9535_9597 (by decide +kernel)
theorem done_p0_9599 : p0_9599.accept 0 ⟨⟨158720000000,160000000000⟩,⟨6400000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9604 : p0_9604.accept 0 ⟨⟨160000000000,161280000000⟩,⟨6400000000,7040000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9627 : p0_9627.accept 0 ⟨⟨160000000000,160640000000⟩,⟨7040000000,7360000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9644 : p0_9644.accept 0 ⟨⟨160000000000,160640000000⟩,⟨7360000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9627_9657 : f0_9627_9657.accept 0 ⟨⟨160000000000,160640000000⟩,⟨7040000000,7680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_9627 done_p0_9644 (by decide +kernel)
theorem done_p0_9658 : p0_9658.accept 0 ⟨⟨160640000000,161280000000⟩,⟨7040000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9627_9658 : f0_9627_9658.accept 0 ⟨⟨160000000000,161280000000⟩,⟨7040000000,7680000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9627_9657 done_p0_9658 (by decide +kernel)
theorem done_f0_9604_9658 : f0_9604_9658.accept 0 ⟨⟨160000000000,161280000000⟩,⟨6400000000,7680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_9604 done_f0_9627_9658 (by decide +kernel)
theorem done_f0_9599_9658 : f0_9599_9658.accept 0 ⟨⟨158720000000,161280000000⟩,⟨6400000000,7680000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9599 done_f0_9604_9658 (by decide +kernel)
theorem done_f0_9532_9658 : f0_9532_9658.accept 0 ⟨⟨158720000000,161280000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_9532_9597 done_f0_9599_9658 (by decide +kernel)
theorem done_p0_9659 : p0_9659.accept 0 ⟨⟨161280000000,163840000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9532_9659 : f0_9532_9659.accept 0 ⟨⟨158720000000,163840000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9532_9658 done_p0_9659 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
