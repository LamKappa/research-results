import Candidate.Sheet2_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_4999 : p2_4999.accept 2 ⟨⟨122880000000,125440000000⟩,⟨20480000000,23040000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5007 : p2_5007.accept 2 ⟨⟨122880000000,124160000000⟩,⟨23040000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5022 : p2_5022.accept 2 ⟨⟨124160000000,125440000000⟩,⟨23040000000,24320000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5027 : p2_5027.accept 2 ⟨⟨124160000000,124800000000⟩,⟨24320000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5046 : p2_5046.accept 2 ⟨⟨124800000000,125440000000⟩,⟨24320000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5027_5052 : f2_5027_5052.accept 2 ⟨⟨124160000000,125440000000⟩,⟨24320000000,25600000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_5027 done_p2_5046 (by decide +kernel)
theorem done_f2_5022_5052 : f2_5022_5052.accept 2 ⟨⟨124160000000,125440000000⟩,⟨23040000000,25600000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_5022 done_f2_5027_5052 (by decide +kernel)
theorem done_f2_5007_5052 : f2_5007_5052.accept 2 ⟨⟨122880000000,125440000000⟩,⟨23040000000,25600000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_5007 done_f2_5022_5052 (by decide +kernel)
theorem done_f2_4999_5052 : f2_4999_5052.accept 2 ⟨⟨122880000000,125440000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_4999 done_f2_5007_5052 (by decide +kernel)
theorem done_p2_5056 : p2_5056.accept 2 ⟨⟨125440000000,126720000000⟩,⟨20480000000,23040000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5062 : p2_5062.accept 2 ⟨⟨126720000000,128000000000⟩,⟨20480000000,23040000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5056_5086 : f2_5056_5086.accept 2 ⟨⟨125440000000,128000000000⟩,⟨20480000000,23040000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_5056 done_p2_5062 (by decide +kernel)
theorem done_p2_5087 : p2_5087.accept 2 ⟨⟨125440000000,128000000000⟩,⟨23040000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5056_5087 : f2_5056_5087.accept 2 ⟨⟨125440000000,128000000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_5056_5086 done_p2_5087 (by decide +kernel)
theorem done_f2_4999_5087 : f2_4999_5087.accept 2 ⟨⟨122880000000,128000000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_4999_5052 done_f2_5056_5087 (by decide +kernel)
theorem done_p2_5090 : p2_5090.accept 2 ⟨⟨122880000000,128000000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4999_5094 : f2_4999_5094.accept 2 ⟨⟨122880000000,128000000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_4999_5087 done_p2_5090 (by decide +kernel)
theorem done_p2_5098 : p2_5098.accept 2 ⟨⟨128000000000,133120000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4999_5117 : f2_4999_5117.accept 2 ⟨⟨122880000000,133120000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_4999_5094 done_p2_5098 (by decide +kernel)
theorem done_p2_5122 : p2_5122.accept 2 ⟨⟨122880000000,128000000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5137 : p2_5137.accept 2 ⟨⟨128000000000,133120000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5122_5148 : f2_5122_5148.accept 2 ⟨⟨122880000000,133120000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_5122 done_p2_5137 (by decide +kernel)
theorem done_f2_4999_5148 : f2_4999_5148.accept 2 ⟨⟨122880000000,133120000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_4999_5117 done_f2_5122_5148 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
