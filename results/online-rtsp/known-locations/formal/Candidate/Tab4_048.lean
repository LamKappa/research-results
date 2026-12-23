import Candidate.Sheet4_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_6121 : p4_6121.accept 4 ⟨⟨61440000000,64000000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6138 : p4_6138.accept 4 ⟨⟨64000000000,66560000000⟩,⟨122880000000,125440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6151 : p4_6151.accept 4 ⟨⟨64000000000,66560000000⟩,⟨125440000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6138_6162 : f4_6138_6162.accept 4 ⟨⟨64000000000,66560000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_6138 done_p4_6151 (by decide +kernel)
theorem done_f4_6121_6162 : f4_6121_6162.accept 4 ⟨⟨61440000000,66560000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_6121 done_f4_6138_6162 (by decide +kernel)
theorem done_p4_6167 : p4_6167.accept 4 ⟨⟨61440000000,64000000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6183 : p4_6183.accept 4 ⟨⟨64000000000,66560000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6167_6195 : f4_6167_6195.accept 4 ⟨⟨61440000000,66560000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_6167 done_p4_6183 (by decide +kernel)
theorem done_f4_6121_6195 : f4_6121_6195.accept 4 ⟨⟨61440000000,66560000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_6121_6162 done_f4_6167_6195 (by decide +kernel)
theorem done_p4_6202 : p4_6202.accept 4 ⟨⟨66560000000,69120000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6227 : p4_6227.accept 4 ⟨⟨69120000000,71680000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6202_6245 : f4_6202_6245.accept 4 ⟨⟨66560000000,71680000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_6202 done_p4_6227 (by decide +kernel)
theorem done_p4_6251 : p4_6251.accept 4 ⟨⟨66560000000,69120000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6269 : p4_6269.accept 4 ⟨⟨69120000000,71680000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6251_6284 : f4_6251_6284.accept 4 ⟨⟨66560000000,71680000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_6251 done_p4_6269 (by decide +kernel)
theorem done_f4_6202_6284 : f4_6202_6284.accept 4 ⟨⟨66560000000,71680000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_6202_6245 done_f4_6251_6284 (by decide +kernel)
theorem done_f4_6121_6284 : f4_6121_6284.accept 4 ⟨⟨61440000000,71680000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_6121_6195 done_f4_6202_6284 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
