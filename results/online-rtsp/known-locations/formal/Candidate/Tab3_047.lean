import Candidate.Sheet3_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_5960 : p3_5960.accept 3 ⟨⟨20480000000,25600000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5975 : p3_5975.accept 3 ⟨⟨20480000000,25600000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5960_5984 : f3_5960_5984.accept 3 ⟨⟨20480000000,25600000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5960 done_p3_5975 (by decide +kernel)
theorem done_p3_5989 : p3_5989.accept 3 ⟨⟨25600000000,30720000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6004 : p3_6004.accept 3 ⟨⟨25600000000,30720000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5989_6015 : f3_5989_6015.accept 3 ⟨⟨25600000000,30720000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5989 done_p3_6004 (by decide +kernel)
theorem done_f3_5960_6015 : f3_5960_6015.accept 3 ⟨⟨20480000000,30720000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_5960_5984 done_f3_5989_6015 (by decide +kernel)
theorem done_p3_6021 : p3_6021.accept 3 ⟨⟨20480000000,25600000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6045 : p3_6045.accept 3 ⟨⟨25600000000,30720000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6021_6050 : f3_6021_6050.accept 3 ⟨⟨20480000000,30720000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_6021 done_p3_6045 (by decide +kernel)
theorem done_f3_5960_6050 : f3_5960_6050.accept 3 ⟨⟨20480000000,30720000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_5960_6015 done_f3_6021_6050 (by decide +kernel)
theorem done_p3_6057 : p3_6057.accept 3 ⟨⟨30720000000,35840000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6080 : p3_6080.accept 3 ⟨⟨35840000000,40960000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6057_6096 : f3_6057_6096.accept 3 ⟨⟨30720000000,40960000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_6057 done_p3_6080 (by decide +kernel)
theorem done_p3_6100 : p3_6100.accept 3 ⟨⟨30720000000,35840000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6127 : p3_6127.accept 3 ⟨⟨35840000000,40960000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6100_6139 : f3_6100_6139.accept 3 ⟨⟨30720000000,40960000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_6100 done_p3_6127 (by decide +kernel)
theorem done_f3_6057_6139 : f3_6057_6139.accept 3 ⟨⟨30720000000,40960000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_6057_6096 done_f3_6100_6139 (by decide +kernel)
theorem done_f3_5960_6139 : f3_5960_6139.accept 3 ⟨⟨20480000000,40960000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_5960_6050 done_f3_6057_6139 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
