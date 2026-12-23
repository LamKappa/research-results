import Candidate.Sheet2_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_724 : p2_724.accept 2 ⟨⟨71680000000,74240000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_750 : p2_750.accept 2 ⟨⟨74240000000,76800000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_724_754 : f2_724_754.accept 2 ⟨⟨71680000000,76800000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_724 done_p2_750 (by decide +kernel)
theorem done_p2_759 : p2_759.accept 2 ⟨⟨71680000000,74240000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_786 : p2_786.accept 2 ⟨⟨74240000000,76800000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_759_799 : f2_759_799.accept 2 ⟨⟨71680000000,76800000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_759 done_p2_786 (by decide +kernel)
theorem done_f2_724_799 : f2_724_799.accept 2 ⟨⟨71680000000,76800000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_724_754 done_f2_759_799 (by decide +kernel)
theorem done_p2_803 : p2_803.accept 2 ⟨⟨76800000000,81920000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_724_824 : f2_724_824.accept 2 ⟨⟨71680000000,81920000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_724_799 done_p2_803 (by decide +kernel)
theorem done_p2_831 : p2_831.accept 2 ⟨⟨71680000000,76800000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_852 : p2_852.accept 2 ⟨⟨76800000000,79360000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_869 : p2_869.accept 2 ⟨⟨79360000000,81920000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_852_878 : f2_852_878.accept 2 ⟨⟨76800000000,81920000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_852 done_p2_869 (by decide +kernel)
theorem done_p2_880 : p2_880.accept 2 ⟨⟨76800000000,81920000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_852_881 : f2_852_881.accept 2 ⟨⟨76800000000,81920000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_852_878 done_p2_880 (by decide +kernel)
theorem done_f2_831_881 : f2_831_881.accept 2 ⟨⟨71680000000,81920000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_831 done_f2_852_881 (by decide +kernel)
theorem done_f2_724_881 : f2_724_881.accept 2 ⟨⟨71680000000,81920000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_724_824 done_f2_831_881 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
