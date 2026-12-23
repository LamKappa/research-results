import Candidate.Sheet4_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_9618 : p4_9618.accept 4 ⟨⟨51200000000,56320000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9639 : p4_9639.accept 4 ⟨⟨51200000000,56320000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9618_9657 : f4_9618_9657.accept 4 ⟨⟨51200000000,56320000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9618 done_p4_9639 (by decide +kernel)
theorem done_p4_9662 : p4_9662.accept 4 ⟨⟨56320000000,61440000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9687 : p4_9687.accept 4 ⟨⟨56320000000,61440000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9662_9704 : f4_9662_9704.accept 4 ⟨⟨56320000000,61440000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9662 done_p4_9687 (by decide +kernel)
theorem done_f4_9618_9704 : f4_9618_9704.accept 4 ⟨⟨51200000000,61440000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_9618_9657 done_f4_9662_9704 (by decide +kernel)
theorem done_p4_9710 : p4_9710.accept 4 ⟨⟨51200000000,53760000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9719 : p4_9719.accept 4 ⟨⟨53760000000,56320000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9710_9735 : f4_9710_9735.accept 4 ⟨⟨51200000000,56320000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_9710 done_p4_9719 (by decide +kernel)
theorem done_p4_9739 : p4_9739.accept 4 ⟨⟨51200000000,56320000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9710_9760 : f4_9710_9760.accept 4 ⟨⟨51200000000,56320000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_9710_9735 done_p4_9739 (by decide +kernel)
theorem done_p4_9765 : p4_9765.accept 4 ⟨⟨56320000000,61440000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9780 : p4_9780.accept 4 ⟨⟨56320000000,61440000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9765_9795 : f4_9765_9795.accept 4 ⟨⟨56320000000,61440000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9765 done_p4_9780 (by decide +kernel)
theorem done_f4_9710_9795 : f4_9710_9795.accept 4 ⟨⟨51200000000,61440000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_9710_9760 done_f4_9765_9795 (by decide +kernel)
theorem done_f4_9618_9795 : f4_9618_9795.accept 4 ⟨⟨51200000000,61440000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_9618_9704 done_f4_9710_9795 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
