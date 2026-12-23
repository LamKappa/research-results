import Candidate.Sheet4_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_6828 : p4_6828.accept 4 ⟨⟨76800000000,79360000000⟩,⟨133120000000,135680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6844 : p4_6844.accept 4 ⟨⟨76800000000,79360000000⟩,⟨135680000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6828_6856 : f4_6828_6856.accept 4 ⟨⟨76800000000,79360000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_6828 done_p4_6844 (by decide +kernel)
theorem done_p4_6860 : p4_6860.accept 4 ⟨⟨79360000000,81920000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6828_6881 : f4_6828_6881.accept 4 ⟨⟨76800000000,81920000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_6828_6856 done_p4_6860 (by decide +kernel)
theorem done_p4_6887 : p4_6887.accept 4 ⟨⟨76800000000,79360000000⟩,⟨138240000000,140800000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_6904 : p4_6904.accept 4 ⟨⟨76800000000,79360000000⟩,⟨140800000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6887_6911 : f4_6887_6911.accept 4 ⟨⟨76800000000,79360000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_6887 done_p4_6904 (by decide +kernel)
theorem done_p4_6916 : p4_6916.accept 4 ⟨⟨79360000000,81920000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_6887_6934 : f4_6887_6934.accept 4 ⟨⟨76800000000,81920000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_6887_6911 done_p4_6916 (by decide +kernel)
theorem done_f4_6828_6934 : f4_6828_6934.accept 4 ⟨⟨76800000000,81920000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_6828_6881 done_f4_6887_6934 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
