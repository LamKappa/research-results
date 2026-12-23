import Candidate.Sheet1_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_5945 : p1_5945.accept 1 ⟨⟨20480000000,30720000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5970 : p1_5970.accept 1 ⟨⟨30720000000,40960000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5945_5978 : f1_5945_5978.accept 1 ⟨⟨20480000000,40960000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_5945 done_p1_5970 (by decide +kernel)
theorem done_p1_5984 : p1_5984.accept 1 ⟨⟨20480000000,30720000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5999 : p1_5999.accept 1 ⟨⟨20480000000,30720000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5984_6008 : f1_5984_6008.accept 1 ⟨⟨20480000000,30720000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_5984 done_p1_5999 (by decide +kernel)
theorem done_p1_6012 : p1_6012.accept 1 ⟨⟨30720000000,40960000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5984_6021 : f1_5984_6021.accept 1 ⟨⟨20480000000,40960000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_5984_6008 done_p1_6012 (by decide +kernel)
theorem done_f1_5945_6021 : f1_5945_6021.accept 1 ⟨⟨20480000000,40960000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_5945_5978 done_f1_5984_6021 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
