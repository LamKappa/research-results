import Candidate.Sheet0_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_832 : p0_832.accept 0 ⟨⟨10240000000,15360000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_847 : p0_847.accept 0 ⟨⟨10240000000,15360000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_832_860 : f0_832_860.accept 0 ⟨⟨10240000000,15360000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_832 done_p0_847 (by decide +kernel)
theorem done_p0_865 : p0_865.accept 0 ⟨⟨15360000000,17920000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_883 : p0_883.accept 0 ⟨⟨17920000000,20480000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_865_890 : f0_865_890.accept 0 ⟨⟨15360000000,20480000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_865 done_p0_883 (by decide +kernel)
theorem done_p0_894 : p0_894.accept 0 ⟨⟨15360000000,20480000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_865_905 : f0_865_905.accept 0 ⟨⟨15360000000,20480000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_865_890 done_p0_894 (by decide +kernel)
theorem done_f0_832_905 : f0_832_905.accept 0 ⟨⟨10240000000,20480000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_832_860 done_f0_865_905 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
