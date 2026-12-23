import Candidate.Sheet4_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_7130 : p4_7130.accept 4 ⟨⟨61440000000,64000000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7147 : p4_7147.accept 4 ⟨⟨64000000000,66560000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7130_7160 : f4_7130_7160.accept 4 ⟨⟨61440000000,66560000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_7130 done_p4_7147 (by decide +kernel)
theorem done_p4_7165 : p4_7165.accept 4 ⟨⟨61440000000,64000000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7180 : p4_7180.accept 4 ⟨⟨64000000000,66560000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7165_7191 : f4_7165_7191.accept 4 ⟨⟨61440000000,66560000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_7165 done_p4_7180 (by decide +kernel)
theorem done_f4_7130_7191 : f4_7130_7191.accept 4 ⟨⟨61440000000,66560000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_7130_7160 done_f4_7165_7191 (by decide +kernel)
theorem done_p4_7198 : p4_7198.accept 4 ⟨⟨66560000000,69120000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7222 : p4_7222.accept 4 ⟨⟨69120000000,71680000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7198_7233 : f4_7198_7233.accept 4 ⟨⟨66560000000,71680000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_7198 done_p4_7222 (by decide +kernel)
theorem done_p4_7238 : p4_7238.accept 4 ⟨⟨66560000000,69120000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7257 : p4_7257.accept 4 ⟨⟨69120000000,71680000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7238_7272 : f4_7238_7272.accept 4 ⟨⟨66560000000,71680000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_7238 done_p4_7257 (by decide +kernel)
theorem done_f4_7198_7272 : f4_7198_7272.accept 4 ⟨⟨66560000000,71680000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_7198_7233 done_f4_7238_7272 (by decide +kernel)
theorem done_f4_7130_7272 : f4_7130_7272.accept 4 ⟨⟨61440000000,71680000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_7130_7191 done_f4_7198_7272 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
