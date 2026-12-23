import Candidate.Sheet4_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_2980 : p4_2980.accept 4 ⟨⟨56320000000,61440000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2994 : p4_2994.accept 4 ⟨⟨56320000000,58880000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3010 : p4_3010.accept 4 ⟨⟨56320000000,57600000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3028 : p4_3028.accept 4 ⟨⟨57600000000,58880000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3010_3034 : f4_3010_3034.accept 4 ⟨⟨56320000000,58880000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_3010 done_p4_3028 (by decide +kernel)
theorem done_f4_2994_3034 : f4_2994_3034.accept 4 ⟨⟨56320000000,58880000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_2994 done_f4_3010_3034 (by decide +kernel)
theorem done_p4_3036 : p4_3036.accept 4 ⟨⟨58880000000,61440000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2994_3047 : f4_2994_3047.accept 4 ⟨⟨56320000000,61440000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_2994_3034 done_p4_3036 (by decide +kernel)
theorem done_f4_2980_3047 : f4_2980_3047.accept 4 ⟨⟨56320000000,61440000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_2980 done_f4_2994_3047 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
