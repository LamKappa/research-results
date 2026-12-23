import Candidate.Sheet3_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_7857 : p3_7857.accept 3 ⟨⟨51200000000,56320000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7871 : p3_7871.accept 3 ⟨⟨51200000000,53760000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7891 : p3_7891.accept 3 ⟨⟨53760000000,56320000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7871_7897 : f3_7871_7897.accept 3 ⟨⟨51200000000,56320000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_7871 done_p3_7891 (by decide +kernel)
theorem done_f3_7857_7897 : f3_7857_7897.accept 3 ⟨⟨51200000000,56320000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_7857 done_f3_7871_7897 (by decide +kernel)
theorem done_p3_7901 : p3_7901.accept 3 ⟨⟨56320000000,61440000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7857_7914 : f3_7857_7914.accept 3 ⟨⟨51200000000,61440000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_7857_7897 done_p3_7901 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
