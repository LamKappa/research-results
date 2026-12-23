import Candidate.Sheet4_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_16850 : p4_16850.accept 4 ⟨⟨81920000000,87040000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16865 : p4_16865.accept 4 ⟨⟨81920000000,87040000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16850_16876 : f4_16850_16876.accept 4 ⟨⟨81920000000,87040000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_16850 done_p4_16865 (by decide +kernel)
theorem done_p4_16882 : p4_16882.accept 4 ⟨⟨87040000000,89600000000⟩,⟨184320000000,186880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16900 : p4_16900.accept 4 ⟨⟨87040000000,88320000000⟩,⟨186880000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16924 : p4_16924.accept 4 ⟨⟨88320000000,89600000000⟩,⟨186880000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16900_16931 : f4_16900_16931.accept 4 ⟨⟨87040000000,89600000000⟩,⟨186880000000,189440000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_16900 done_p4_16924 (by decide +kernel)
theorem done_f4_16882_16931 : f4_16882_16931.accept 4 ⟨⟨87040000000,89600000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_16882 done_f4_16900_16931 (by decide +kernel)
theorem done_p4_16934 : p4_16934.accept 4 ⟨⟨89600000000,92160000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16882_16944 : f4_16882_16944.accept 4 ⟨⟨87040000000,92160000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_16882_16931 done_p4_16934 (by decide +kernel)
theorem done_p4_16948 : p4_16948.accept 4 ⟨⟨87040000000,89600000000⟩,⟨189440000000,192000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16973 : p4_16973.accept 4 ⟨⟨87040000000,89600000000⟩,⟨192000000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16948_16974 : f4_16948_16974.accept 4 ⟨⟨87040000000,89600000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_16948 done_p4_16973 (by decide +kernel)
theorem done_p4_16978 : p4_16978.accept 4 ⟨⟨89600000000,92160000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16948_17001 : f4_16948_17001.accept 4 ⟨⟨87040000000,92160000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_16948_16974 done_p4_16978 (by decide +kernel)
theorem done_f4_16882_17001 : f4_16882_17001.accept 4 ⟨⟨87040000000,92160000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_16882_16944 done_f4_16948_17001 (by decide +kernel)
theorem done_f4_16850_17001 : f4_16850_17001.accept 4 ⟨⟨81920000000,92160000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_16850_16876 done_f4_16882_17001 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
