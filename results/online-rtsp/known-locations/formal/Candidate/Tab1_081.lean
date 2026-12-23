import Candidate.Sheet1_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_9827 : p1_9827.accept 1 ⟨⟨61440000000,66560000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9852 : p1_9852.accept 1 ⟨⟨66560000000,71680000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9827_9872 : f1_9827_9872.accept 1 ⟨⟨61440000000,71680000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_9827 done_p1_9852 (by decide +kernel)
theorem done_p1_9877 : p1_9877.accept 1 ⟨⟨61440000000,66560000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9895 : p1_9895.accept 1 ⟨⟨66560000000,71680000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9877_9917 : f1_9877_9917.accept 1 ⟨⟨61440000000,71680000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_9877 done_p1_9895 (by decide +kernel)
theorem done_f1_9827_9917 : f1_9827_9917.accept 1 ⟨⟨61440000000,71680000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_9827_9872 done_f1_9877_9917 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
