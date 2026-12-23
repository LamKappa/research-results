import Candidate.Sheet4_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_11581 : p4_11581.accept 4 ⟨⟨40960000000,51200000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11596 : p4_11596.accept 4 ⟨⟨40960000000,51200000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11581_11607 : f4_11581_11607.accept 4 ⟨⟨40960000000,51200000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_11581 done_p4_11596 (by decide +kernel)
theorem done_p4_11613 : p4_11613.accept 4 ⟨⟨51200000000,56320000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11629 : p4_11629.accept 4 ⟨⟨56320000000,61440000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11613_11637 : f4_11613_11637.accept 4 ⟨⟨51200000000,61440000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_11613 done_p4_11629 (by decide +kernel)
theorem done_p4_11641 : p4_11641.accept 4 ⟨⟨51200000000,56320000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11655 : p4_11655.accept 4 ⟨⟨56320000000,61440000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11641_11670 : f4_11641_11670.accept 4 ⟨⟨51200000000,61440000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_11641 done_p4_11655 (by decide +kernel)
theorem done_f4_11613_11670 : f4_11613_11670.accept 4 ⟨⟨51200000000,61440000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_11613_11637 done_f4_11641_11670 (by decide +kernel)
theorem done_f4_11581_11670 : f4_11581_11670.accept 4 ⟨⟨40960000000,61440000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_11581_11607 done_f4_11613_11670 (by decide +kernel)
theorem done_p4_11676 : p4_11676.accept 4 ⟨⟨40960000000,51200000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11691 : p4_11691.accept 4 ⟨⟨40960000000,51200000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11676_11702 : f4_11676_11702.accept 4 ⟨⟨40960000000,51200000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_11676 done_p4_11691 (by decide +kernel)
theorem done_p4_11707 : p4_11707.accept 4 ⟨⟨51200000000,61440000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11734 : p4_11734.accept 4 ⟨⟨51200000000,61440000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11707_11751 : f4_11707_11751.accept 4 ⟨⟨51200000000,61440000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_11707 done_p4_11734 (by decide +kernel)
theorem done_f4_11676_11751 : f4_11676_11751.accept 4 ⟨⟨40960000000,61440000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_11676_11702 done_f4_11707_11751 (by decide +kernel)
theorem done_f4_11581_11751 : f4_11581_11751.accept 4 ⟨⟨40960000000,61440000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_11581_11670 done_f4_11676_11751 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
