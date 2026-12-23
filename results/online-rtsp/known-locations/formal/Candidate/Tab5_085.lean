import Candidate.Sheet5_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_10744 : p5_10744.accept 5 ⟨⟨51200000000,61440000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10771 : p5_10771.accept 5 ⟨⟨51200000000,56320000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10794 : p5_10794.accept 5 ⟨⟨51200000000,56320000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10771_10805 : f5_10771_10805.accept 5 ⟨⟨51200000000,56320000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10771 done_p5_10794 (by decide +kernel)
theorem done_p5_10810 : p5_10810.accept 5 ⟨⟨56320000000,61440000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10824 : p5_10824.accept 5 ⟨⟨56320000000,61440000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10810_10844 : f5_10810_10844.accept 5 ⟨⟨56320000000,61440000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10810 done_p5_10824 (by decide +kernel)
theorem done_f5_10771_10844 : f5_10771_10844.accept 5 ⟨⟨51200000000,61440000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_10771_10805 done_f5_10810_10844 (by decide +kernel)
theorem done_f5_10744_10844 : f5_10744_10844.accept 5 ⟨⟨51200000000,61440000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10744 done_f5_10771_10844 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
