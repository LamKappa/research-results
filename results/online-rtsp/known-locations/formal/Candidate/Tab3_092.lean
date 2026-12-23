import Candidate.Sheet3_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_11845 : p3_11845.accept 3 ⟨⟨61440000000,64000000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11853 : p3_11853.accept 3 ⟨⟨64000000000,66560000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11845_11876 : f3_11845_11876.accept 3 ⟨⟨61440000000,66560000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_11845 done_p3_11853 (by decide +kernel)
theorem done_p3_11881 : p3_11881.accept 3 ⟨⟨61440000000,64000000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11894 : p3_11894.accept 3 ⟨⟨64000000000,66560000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11881_11909 : f3_11881_11909.accept 3 ⟨⟨61440000000,66560000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_11881 done_p3_11894 (by decide +kernel)
theorem done_f3_11845_11909 : f3_11845_11909.accept 3 ⟨⟨61440000000,66560000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_11845_11876 done_f3_11881_11909 (by decide +kernel)
theorem done_p3_11914 : p3_11914.accept 3 ⟨⟨66560000000,69120000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11935 : p3_11935.accept 3 ⟨⟨69120000000,71680000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11914_11951 : f3_11914_11951.accept 3 ⟨⟨66560000000,71680000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_11914 done_p3_11935 (by decide +kernel)
theorem done_p3_11957 : p3_11957.accept 3 ⟨⟨66560000000,69120000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11979 : p3_11979.accept 3 ⟨⟨69120000000,71680000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11957_11996 : f3_11957_11996.accept 3 ⟨⟨66560000000,71680000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_11957 done_p3_11979 (by decide +kernel)
theorem done_f3_11914_11996 : f3_11914_11996.accept 3 ⟨⟨66560000000,71680000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_11914_11951 done_f3_11957_11996 (by decide +kernel)
theorem done_f3_11845_11996 : f3_11845_11996.accept 3 ⟨⟨61440000000,71680000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_11845_11909 done_f3_11914_11996 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
