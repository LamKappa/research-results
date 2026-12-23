import Candidate.Sheet4_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_11758 : p4_11758.accept 4 ⟨⟨61440000000,71680000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11777 : p4_11777.accept 4 ⟨⟨61440000000,71680000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11758_11798 : f4_11758_11798.accept 4 ⟨⟨61440000000,71680000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_11758 done_p4_11777 (by decide +kernel)
theorem done_p4_11805 : p4_11805.accept 4 ⟨⟨71680000000,76800000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11832 : p4_11832.accept 4 ⟨⟨76800000000,81920000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11805_11850 : f4_11805_11850.accept 4 ⟨⟨71680000000,81920000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_11805 done_p4_11832 (by decide +kernel)
theorem done_p4_11854 : p4_11854.accept 4 ⟨⟨71680000000,76800000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11871 : p4_11871.accept 4 ⟨⟨76800000000,81920000000⟩,⟨296960000000,302080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11886 : p4_11886.accept 4 ⟨⟨76800000000,81920000000⟩,⟨302080000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11871_11897 : f4_11871_11897.accept 4 ⟨⟨76800000000,81920000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_11871 done_p4_11886 (by decide +kernel)
theorem done_f4_11854_11897 : f4_11854_11897.accept 4 ⟨⟨71680000000,81920000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_11854 done_f4_11871_11897 (by decide +kernel)
theorem done_f4_11805_11897 : f4_11805_11897.accept 4 ⟨⟨71680000000,81920000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_11805_11850 done_f4_11854_11897 (by decide +kernel)
theorem done_f4_11758_11897 : f4_11758_11897.accept 4 ⟨⟨61440000000,81920000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_11758_11798 done_f4_11805_11897 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
