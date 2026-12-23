import Candidate.Sheet4_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_18715 : p4_18715.accept 4 ⟨⟨117760000000,120320000000⟩,⟨194560000000,197120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18723 : p4_18723.accept 4 ⟨⟨117760000000,120320000000⟩,⟨197120000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18715_18742 : f4_18715_18742.accept 4 ⟨⟨117760000000,120320000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_18715 done_p4_18723 (by decide +kernel)
theorem done_p4_18746 : p4_18746.accept 4 ⟨⟨120320000000,122880000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18715_18753 : f4_18715_18753.accept 4 ⟨⟨117760000000,122880000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_18715_18742 done_p4_18746 (by decide +kernel)
theorem done_p4_18761 : p4_18761.accept 4 ⟨⟨117760000000,119040000000⟩,⟨199680000000,202240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18782 : p4_18782.accept 4 ⟨⟨119040000000,120320000000⟩,⟨199680000000,200960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18795 : p4_18795.accept 4 ⟨⟨119040000000,120320000000⟩,⟨200960000000,202240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18782_18806 : f4_18782_18806.accept 4 ⟨⟨119040000000,120320000000⟩,⟨199680000000,202240000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_18782 done_p4_18795 (by decide +kernel)
theorem done_f4_18761_18806 : f4_18761_18806.accept 4 ⟨⟨117760000000,120320000000⟩,⟨199680000000,202240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_18761 done_f4_18782_18806 (by decide +kernel)
theorem done_p4_18810 : p4_18810.accept 4 ⟨⟨117760000000,120320000000⟩,⟨202240000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18761_18829 : f4_18761_18829.accept 4 ⟨⟨117760000000,120320000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_18761_18806 done_p4_18810 (by decide +kernel)
theorem done_p4_18833 : p4_18833.accept 4 ⟨⟨120320000000,122880000000⟩,⟨199680000000,202240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18849 : p4_18849.accept 4 ⟨⟨120320000000,121600000000⟩,⟨202240000000,203520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18864 : p4_18864.accept 4 ⟨⟨120320000000,121600000000⟩,⟨203520000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18849_18875 : f4_18849_18875.accept 4 ⟨⟨120320000000,121600000000⟩,⟨202240000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_18849 done_p4_18864 (by decide +kernel)
theorem done_p4_18879 : p4_18879.accept 4 ⟨⟨121600000000,122880000000⟩,⟨202240000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18849_18896 : f4_18849_18896.accept 4 ⟨⟨120320000000,122880000000⟩,⟨202240000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_18849_18875 done_p4_18879 (by decide +kernel)
theorem done_f4_18833_18896 : f4_18833_18896.accept 4 ⟨⟨120320000000,122880000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_18833 done_f4_18849_18896 (by decide +kernel)
theorem done_f4_18761_18896 : f4_18761_18896.accept 4 ⟨⟨117760000000,122880000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_18761_18829 done_f4_18833_18896 (by decide +kernel)
theorem done_f4_18715_18896 : f4_18715_18896.accept 4 ⟨⟨117760000000,122880000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_18715_18753 done_f4_18761_18896 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
