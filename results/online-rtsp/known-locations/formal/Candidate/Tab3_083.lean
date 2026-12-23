import Candidate.Sheet3_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_10773 : p3_10773.accept 3 ⟨⟨76800000000,79360000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10780 : p3_10780.accept 3 ⟨⟨76800000000,78080000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10783 : p3_10783.accept 3 ⟨⟨78080000000,79360000000⟩,⟨115200000000,116480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10785 : p3_10785.accept 3 ⟨⟨78080000000,78720000000⟩,⟨116480000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10787 : p3_10787.accept 3 ⟨⟨78720000000,79360000000⟩,⟨116480000000,117120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10793 : p3_10793.accept 3 ⟨⟨78720000000,79040000000⟩,⟨117120000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10820 : p3_10820.accept 3 ⟨⟨79040000000,79200000000⟩,⟨117120000000,117440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10834 : p3_10834.accept 3 ⟨⟨79200000000,79360000000⟩,⟨117120000000,117440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10820_10843 : f3_10820_10843.accept 3 ⟨⟨79040000000,79360000000⟩,⟨117120000000,117440000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_10820 done_p3_10834 (by decide +kernel)
theorem done_p3_10847 : p3_10847.accept 3 ⟨⟨79040000000,79360000000⟩,⟨117440000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10820_10856 : f3_10820_10856.accept 3 ⟨⟨79040000000,79360000000⟩,⟨117120000000,117760000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_10820_10843 done_p3_10847 (by decide +kernel)
theorem done_f3_10793_10856 : f3_10793_10856.accept 3 ⟨⟨78720000000,79360000000⟩,⟨117120000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_10793 done_f3_10820_10856 (by decide +kernel)
theorem done_f3_10787_10856 : f3_10787_10856.accept 3 ⟨⟨78720000000,79360000000⟩,⟨116480000000,117760000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_10787 done_f3_10793_10856 (by decide +kernel)
theorem done_f3_10785_10856 : f3_10785_10856.accept 3 ⟨⟨78080000000,79360000000⟩,⟨116480000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_10785 done_f3_10787_10856 (by decide +kernel)
theorem done_f3_10783_10856 : f3_10783_10856.accept 3 ⟨⟨78080000000,79360000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_10783 done_f3_10785_10856 (by decide +kernel)
theorem done_f3_10780_10856 : f3_10780_10856.accept 3 ⟨⟨76800000000,79360000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_10780 done_f3_10783_10856 (by decide +kernel)
theorem done_f3_10773_10856 : f3_10773_10856.accept 3 ⟨⟨76800000000,79360000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_10773 done_f3_10780_10856 (by decide +kernel)
theorem done_p3_10860 : p3_10860.accept 3 ⟨⟨79360000000,81920000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10773_10877 : f3_10773_10877.accept 3 ⟨⟨76800000000,81920000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_10773_10856 done_p3_10860 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
