import Candidate.Sheet4_14
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_25671 : p4_25671.accept 4 ⟨⟨143360000000,148480000000⟩,⟨286720000000,291840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_25686 : p4_25686.accept 4 ⟨⟨143360000000,148480000000⟩,⟨291840000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25671_25697 : f4_25671_25697.accept 4 ⟨⟨143360000000,148480000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_25671 done_p4_25686 (by decide +kernel)
theorem done_p4_25700 : p4_25700.accept 4 ⟨⟨148480000000,153600000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25671_25704 : f4_25671_25704.accept 4 ⟨⟨143360000000,153600000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_25671_25697 done_p4_25700 (by decide +kernel)
theorem done_p4_25710 : p4_25710.accept 4 ⟨⟨143360000000,153600000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25671_25725 : f4_25671_25725.accept 4 ⟨⟨143360000000,153600000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_25671_25704 done_p4_25710 (by decide +kernel)
theorem done_p4_25730 : p4_25730.accept 4 ⟨⟨153600000000,163840000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25671_25752 : f4_25671_25752.accept 4 ⟨⟨143360000000,163840000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_25671_25725 done_p4_25730 (by decide +kernel)
theorem done_p4_25758 : p4_25758.accept 4 ⟨⟨143360000000,153600000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_25783 : p4_25783.accept 4 ⟨⟨143360000000,153600000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25758_25800 : f4_25758_25800.accept 4 ⟨⟨143360000000,153600000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_25758 done_p4_25783 (by decide +kernel)
theorem done_p4_25804 : p4_25804.accept 4 ⟨⟨153600000000,163840000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25758_25813 : f4_25758_25813.accept 4 ⟨⟨143360000000,163840000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_25758_25800 done_p4_25804 (by decide +kernel)
theorem done_f4_25671_25813 : f4_25671_25813.accept 4 ⟨⟨143360000000,163840000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_25671_25752 done_f4_25758_25813 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
