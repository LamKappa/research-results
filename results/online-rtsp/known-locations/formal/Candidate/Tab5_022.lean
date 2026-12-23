import Candidate.Sheet5_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_2667 : p5_2667.accept 5 ⟨⟨10240000000,12800000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2675 : p5_2675.accept 5 ⟨⟨12800000000,15360000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2667_2694 : f5_2667_2694.accept 5 ⟨⟨10240000000,15360000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_2667 done_p5_2675 (by decide +kernel)
theorem done_p5_2698 : p5_2698.accept 5 ⟨⟨10240000000,15360000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2667_2721 : f5_2667_2721.accept 5 ⟨⟨10240000000,15360000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_2667_2694 done_p5_2698 (by decide +kernel)
theorem done_p5_2728 : p5_2728.accept 5 ⟨⟨15360000000,17920000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2743 : p5_2743.accept 5 ⟨⟨15360000000,17920000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2728_2754 : f5_2728_2754.accept 5 ⟨⟨15360000000,17920000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2728 done_p5_2743 (by decide +kernel)
theorem done_p5_2759 : p5_2759.accept 5 ⟨⟨17920000000,20480000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2774 : p5_2774.accept 5 ⟨⟨17920000000,20480000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2759_2785 : f5_2759_2785.accept 5 ⟨⟨17920000000,20480000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2759 done_p5_2774 (by decide +kernel)
theorem done_f5_2728_2785 : f5_2728_2785.accept 5 ⟨⟨15360000000,20480000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_2728_2754 done_f5_2759_2785 (by decide +kernel)
theorem done_p5_2791 : p5_2791.accept 5 ⟨⟨15360000000,17920000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2806 : p5_2806.accept 5 ⟨⟨15360000000,17920000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2791_2817 : f5_2791_2817.accept 5 ⟨⟨15360000000,17920000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2791 done_p5_2806 (by decide +kernel)
theorem done_p5_2822 : p5_2822.accept 5 ⟨⟨17920000000,20480000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2837 : p5_2837.accept 5 ⟨⟨17920000000,20480000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2822_2848 : f5_2822_2848.accept 5 ⟨⟨17920000000,20480000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2822 done_p5_2837 (by decide +kernel)
theorem done_f5_2791_2848 : f5_2791_2848.accept 5 ⟨⟨15360000000,20480000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_2791_2817 done_f5_2822_2848 (by decide +kernel)
theorem done_f5_2728_2848 : f5_2728_2848.accept 5 ⟨⟨15360000000,20480000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_2728_2785 done_f5_2791_2848 (by decide +kernel)
theorem done_f5_2667_2848 : f5_2667_2848.accept 5 ⟨⟨10240000000,20480000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_2667_2721 done_f5_2728_2848 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
