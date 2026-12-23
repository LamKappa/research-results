import Candidate.Sheet0_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_9756 : p0_9756.accept 0 ⟨⟨143360000000,153600000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9760 : p0_9760.accept 0 ⟨⟨153600000000,156160000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9763 : p0_9763.accept 0 ⟨⟨156160000000,157440000000⟩,⟨10240000000,12800000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9766 : p0_9766.accept 0 ⟨⟨157440000000,158720000000⟩,⟨10240000000,11520000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9787 : p0_9787.accept 0 ⟨⟨157440000000,158080000000⟩,⟨11520000000,12800000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9804 : p0_9804.accept 0 ⟨⟨158080000000,158720000000⟩,⟨11520000000,12800000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9787_9822 : f0_9787_9822.accept 0 ⟨⟨157440000000,158720000000⟩,⟨11520000000,12800000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9787 done_p0_9804 (by decide +kernel)
theorem done_f0_9766_9822 : f0_9766_9822.accept 0 ⟨⟨157440000000,158720000000⟩,⟨10240000000,12800000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_9766 done_f0_9787_9822 (by decide +kernel)
theorem done_f0_9763_9822 : f0_9763_9822.accept 0 ⟨⟨156160000000,158720000000⟩,⟨10240000000,12800000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9763 done_f0_9766_9822 (by decide +kernel)
theorem done_p0_9826 : p0_9826.accept 0 ⟨⟨156160000000,157440000000⟩,⟨12800000000,14080000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9843 : p0_9843.accept 0 ⟨⟨156160000000,157440000000⟩,⟨14080000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9826_9866 : f0_9826_9866.accept 0 ⟨⟨156160000000,157440000000⟩,⟨12800000000,15360000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_9826 done_p0_9843 (by decide +kernel)
theorem done_p0_9867 : p0_9867.accept 0 ⟨⟨157440000000,158720000000⟩,⟨12800000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9826_9867 : f0_9826_9867.accept 0 ⟨⟨156160000000,158720000000⟩,⟨12800000000,15360000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9826_9866 done_p0_9867 (by decide +kernel)
theorem done_f0_9763_9867 : f0_9763_9867.accept 0 ⟨⟨156160000000,158720000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_9763_9822 done_f0_9826_9867 (by decide +kernel)
theorem done_f0_9760_9867 : f0_9760_9867.accept 0 ⟨⟨153600000000,158720000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9760 done_f0_9763_9867 (by decide +kernel)
theorem done_p0_9871 : p0_9871.accept 0 ⟨⟨153600000000,154880000000⟩,⟨15360000000,17920000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9874 : p0_9874.accept 0 ⟨⟨154880000000,156160000000⟩,⟨15360000000,16640000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9887 : p0_9887.accept 0 ⟨⟨154880000000,156160000000⟩,⟨16640000000,17920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9874_9902 : f0_9874_9902.accept 0 ⟨⟨154880000000,156160000000⟩,⟨15360000000,17920000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_9874 done_p0_9887 (by decide +kernel)
theorem done_f0_9871_9902 : f0_9871_9902.accept 0 ⟨⟨153600000000,156160000000⟩,⟨15360000000,17920000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9871 done_f0_9874_9902 (by decide +kernel)
theorem done_p0_9906 : p0_9906.accept 0 ⟨⟨153600000000,156160000000⟩,⟨17920000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9871_9929 : f0_9871_9929.accept 0 ⟨⟨153600000000,156160000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_9871_9902 done_p0_9906 (by decide +kernel)
theorem done_p0_9930 : p0_9930.accept 0 ⟨⟨156160000000,158720000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9871_9930 : f0_9871_9930.accept 0 ⟨⟨153600000000,158720000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9871_9929 done_p0_9930 (by decide +kernel)
theorem done_f0_9760_9930 : f0_9760_9930.accept 0 ⟨⟨153600000000,158720000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_9760_9867 done_f0_9871_9930 (by decide +kernel)
theorem done_p0_9931 : p0_9931.accept 0 ⟨⟨158720000000,163840000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9760_9931 : f0_9760_9931.accept 0 ⟨⟨153600000000,163840000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9760_9930 done_p0_9931 (by decide +kernel)
theorem done_f0_9756_9931 : f0_9756_9931.accept 0 ⟨⟨143360000000,163840000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9756 done_f0_9760_9931 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
