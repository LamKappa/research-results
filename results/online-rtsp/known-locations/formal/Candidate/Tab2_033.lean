import Candidate.Sheet2_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_3873 : p2_3873.accept 2 ⟨⟨40960000000,61440000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3890 : p2_3890.accept 2 ⟨⟨40960000000,61440000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3873_3901 : f2_3873_3901.accept 2 ⟨⟨40960000000,61440000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_3873 done_p2_3890 (by decide +kernel)
theorem done_p2_3906 : p2_3906.accept 2 ⟨⟨61440000000,81920000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3933 : p2_3933.accept 2 ⟨⟨61440000000,81920000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3906_3952 : f2_3906_3952.accept 2 ⟨⟨61440000000,81920000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_3906 done_p2_3933 (by decide +kernel)
theorem done_f2_3873_3952 : f2_3873_3952.accept 2 ⟨⟨40960000000,81920000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_3873_3901 done_f2_3906_3952 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
