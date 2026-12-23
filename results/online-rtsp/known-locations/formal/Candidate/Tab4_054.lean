import Candidate.Sheet4_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_6944 : p4_6944.accept 4 ⟨⟨61440000000,64000000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6971 : p4_6971.accept 4 ⟨⟨64000000000,66560000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6944_6991 : f4_6944_6991.accept 4 ⟨⟨61440000000,66560000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_6944 done_p4_6971 (by decide +kernel)
theorem done_p4_6997 : p4_6997.accept 4 ⟨⟨61440000000,64000000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7017 : p4_7017.accept 4 ⟨⟨64000000000,66560000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6997_7038 : f4_6997_7038.accept 4 ⟨⟨61440000000,66560000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_6997 done_p4_7017 (by decide +kernel)
theorem done_f4_6944_7038 : f4_6944_7038.accept 4 ⟨⟨61440000000,66560000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_6944_6991 done_f4_6997_7038 (by decide +kernel)
theorem done_p4_7045 : p4_7045.accept 4 ⟨⟨66560000000,69120000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7067 : p4_7067.accept 4 ⟨⟨69120000000,71680000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7045_7084 : f4_7045_7084.accept 4 ⟨⟨66560000000,71680000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_7045 done_p4_7067 (by decide +kernel)
theorem done_p4_7090 : p4_7090.accept 4 ⟨⟨66560000000,69120000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7112 : p4_7112.accept 4 ⟨⟨69120000000,71680000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7090_7123 : f4_7090_7123.accept 4 ⟨⟨66560000000,71680000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_7090 done_p4_7112 (by decide +kernel)
theorem done_f4_7045_7123 : f4_7045_7123.accept 4 ⟨⟨66560000000,71680000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_7045_7084 done_f4_7090_7123 (by decide +kernel)
theorem done_f4_6944_7123 : f4_6944_7123.accept 4 ⟨⟨61440000000,71680000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_6944_7038 done_f4_7045_7123 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
