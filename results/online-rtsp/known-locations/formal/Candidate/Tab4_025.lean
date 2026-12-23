import Candidate.Sheet4_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_3271 : p4_3271.accept 4 ⟨⟨56320000000,58880000000⟩,⟨97280000000,99840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3295 : p4_3295.accept 4 ⟨⟨56320000000,58880000000⟩,⟨99840000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3271_3307 : f4_3271_3307.accept 4 ⟨⟨56320000000,58880000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_3271 done_p4_3295 (by decide +kernel)
theorem done_p4_3312 : p4_3312.accept 4 ⟨⟨58880000000,61440000000⟩,⟨97280000000,99840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3330 : p4_3330.accept 4 ⟨⟨58880000000,60160000000⟩,⟨99840000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3342 : p4_3342.accept 4 ⟨⟨60160000000,61440000000⟩,⟨99840000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3330_3356 : f4_3330_3356.accept 4 ⟨⟨58880000000,61440000000⟩,⟨99840000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_3330 done_p4_3342 (by decide +kernel)
theorem done_f4_3312_3356 : f4_3312_3356.accept 4 ⟨⟨58880000000,61440000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_3312 done_f4_3330_3356 (by decide +kernel)
theorem done_f4_3271_3356 : f4_3271_3356.accept 4 ⟨⟨56320000000,61440000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_3271_3307 done_f4_3312_3356 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
