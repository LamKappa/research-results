import Candidate.Sheet5_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_5916 : p5_5916.accept 5 ⟨⟨20480000000,23040000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5931 : p5_5931.accept 5 ⟨⟨20480000000,23040000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5916_5942 : f5_5916_5942.accept 5 ⟨⟨20480000000,23040000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5916 done_p5_5931 (by decide +kernel)
theorem done_p5_5947 : p5_5947.accept 5 ⟨⟨23040000000,25600000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5962 : p5_5962.accept 5 ⟨⟨23040000000,25600000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5947_5973 : f5_5947_5973.accept 5 ⟨⟨23040000000,25600000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5947 done_p5_5962 (by decide +kernel)
theorem done_f5_5916_5973 : f5_5916_5973.accept 5 ⟨⟨20480000000,25600000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_5916_5942 done_f5_5947_5973 (by decide +kernel)
theorem done_p5_5979 : p5_5979.accept 5 ⟨⟨20480000000,23040000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5994 : p5_5994.accept 5 ⟨⟨20480000000,23040000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5979_6005 : f5_5979_6005.accept 5 ⟨⟨20480000000,23040000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5979 done_p5_5994 (by decide +kernel)
theorem done_p5_6010 : p5_6010.accept 5 ⟨⟨23040000000,25600000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6025 : p5_6025.accept 5 ⟨⟨23040000000,25600000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6010_6036 : f5_6010_6036.accept 5 ⟨⟨23040000000,25600000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6010 done_p5_6025 (by decide +kernel)
theorem done_f5_5979_6036 : f5_5979_6036.accept 5 ⟨⟨20480000000,25600000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_5979_6005 done_f5_6010_6036 (by decide +kernel)
theorem done_f5_5916_6036 : f5_5916_6036.accept 5 ⟨⟨20480000000,25600000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_5916_5973 done_f5_5979_6036 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
