import Candidate.Sheet5_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_9966 : p5_9966.accept 5 ⟨⟨20480000000,25600000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9981 : p5_9981.accept 5 ⟨⟨20480000000,25600000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9966_9992 : f5_9966_9992.accept 5 ⟨⟨20480000000,25600000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9966 done_p5_9981 (by decide +kernel)
theorem done_p5_9997 : p5_9997.accept 5 ⟨⟨25600000000,30720000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10012 : p5_10012.accept 5 ⟨⟨25600000000,30720000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9997_10023 : f5_9997_10023.accept 5 ⟨⟨25600000000,30720000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9997 done_p5_10012 (by decide +kernel)
theorem done_f5_9966_10023 : f5_9966_10023.accept 5 ⟨⟨20480000000,30720000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_9966_9992 done_f5_9997_10023 (by decide +kernel)
theorem done_p5_10029 : p5_10029.accept 5 ⟨⟨20480000000,25600000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10044 : p5_10044.accept 5 ⟨⟨20480000000,25600000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10029_10055 : f5_10029_10055.accept 5 ⟨⟨20480000000,25600000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10029 done_p5_10044 (by decide +kernel)
theorem done_p5_10060 : p5_10060.accept 5 ⟨⟨25600000000,30720000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10075 : p5_10075.accept 5 ⟨⟨25600000000,30720000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10060_10086 : f5_10060_10086.accept 5 ⟨⟨25600000000,30720000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10060 done_p5_10075 (by decide +kernel)
theorem done_f5_10029_10086 : f5_10029_10086.accept 5 ⟨⟨20480000000,30720000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_10029_10055 done_f5_10060_10086 (by decide +kernel)
theorem done_f5_9966_10086 : f5_9966_10086.accept 5 ⟨⟨20480000000,30720000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_9966_10023 done_f5_10029_10086 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
