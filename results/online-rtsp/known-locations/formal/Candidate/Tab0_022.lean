import Candidate.Sheet0_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_2759 : p0_2759.accept 0 ⟨⟨30720000000,33280000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2774 : p0_2774.accept 0 ⟨⟨30720000000,33280000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2759_2785 : f0_2759_2785.accept 0 ⟨⟨30720000000,33280000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2759 done_p0_2774 (by decide +kernel)
theorem done_p0_2790 : p0_2790.accept 0 ⟨⟨33280000000,35840000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2807 : p0_2807.accept 0 ⟨⟨33280000000,35840000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2790_2818 : f0_2790_2818.accept 0 ⟨⟨33280000000,35840000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2790 done_p0_2807 (by decide +kernel)
theorem done_f0_2759_2818 : f0_2759_2818.accept 0 ⟨⟨30720000000,35840000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_2759_2785 done_f0_2790_2818 (by decide +kernel)
theorem done_p0_2824 : p0_2824.accept 0 ⟨⟨30720000000,33280000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2845 : p0_2845.accept 0 ⟨⟨33280000000,35840000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2860 : p0_2860.accept 0 ⟨⟨33280000000,35840000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2845_2871 : f0_2845_2871.accept 0 ⟨⟨33280000000,35840000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2845 done_p0_2860 (by decide +kernel)
theorem done_f0_2824_2871 : f0_2824_2871.accept 0 ⟨⟨30720000000,35840000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_2824 done_f0_2845_2871 (by decide +kernel)
theorem done_f0_2759_2871 : f0_2759_2871.accept 0 ⟨⟨30720000000,35840000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_2759_2818 done_f0_2824_2871 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
