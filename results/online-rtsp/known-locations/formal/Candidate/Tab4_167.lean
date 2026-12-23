import Candidate.Sheet4_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_21750 : p4_21750.accept 4 ⟨⟨143360000000,148480000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21769 : p4_21769.accept 4 ⟨⟨148480000000,151040000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21777 : p4_21777.accept 4 ⟨⟨151040000000,153600000000⟩,⟨163840000000,166400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21790 : p4_21790.accept 4 ⟨⟨151040000000,153600000000⟩,⟨166400000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21777_21801 : f4_21777_21801.accept 4 ⟨⟨151040000000,153600000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_21777 done_p4_21790 (by decide +kernel)
theorem done_f4_21769_21801 : f4_21769_21801.accept 4 ⟨⟨148480000000,153600000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_21769 done_f4_21777_21801 (by decide +kernel)
theorem done_p4_21805 : p4_21805.accept 4 ⟨⟨148480000000,153600000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21769_21818 : f4_21769_21818.accept 4 ⟨⟨148480000000,153600000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_21769_21801 done_p4_21805 (by decide +kernel)
theorem done_f4_21750_21818 : f4_21750_21818.accept 4 ⟨⟨143360000000,153600000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_21750 done_f4_21769_21818 (by decide +kernel)
theorem done_p4_21824 : p4_21824.accept 4 ⟨⟨143360000000,148480000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21839 : p4_21839.accept 4 ⟨⟨143360000000,148480000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21824_21848 : f4_21824_21848.accept 4 ⟨⟨143360000000,148480000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_21824 done_p4_21839 (by decide +kernel)
theorem done_p4_21852 : p4_21852.accept 4 ⟨⟨148480000000,153600000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21824_21863 : f4_21824_21863.accept 4 ⟨⟨143360000000,153600000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_21824_21848 done_p4_21852 (by decide +kernel)
theorem done_f4_21750_21863 : f4_21750_21863.accept 4 ⟨⟨143360000000,153600000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_21750_21818 done_f4_21824_21863 (by decide +kernel)
theorem done_p4_21869 : p4_21869.accept 4 ⟨⟨153600000000,163840000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21885 : p4_21885.accept 4 ⟨⟨153600000000,163840000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21869_21896 : f4_21869_21896.accept 4 ⟨⟨153600000000,163840000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_21869 done_p4_21885 (by decide +kernel)
theorem done_f4_21750_21896 : f4_21750_21896.accept 4 ⟨⟨143360000000,163840000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_21750_21863 done_f4_21869_21896 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
