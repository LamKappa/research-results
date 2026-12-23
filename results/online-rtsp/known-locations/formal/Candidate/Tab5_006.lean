import Candidate.Sheet5_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_817 : p5_817.accept 5 ⟨⟨10240000000,12800000000⟩,⟨0,1280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_832 : p5_832.accept 5 ⟨⟨10240000000,12800000000⟩,⟨1280000000,2560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_817_843 : f5_817_843.accept 5 ⟨⟨10240000000,12800000000⟩,⟨0,2560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_817 done_p5_832 (by decide +kernel)
theorem done_p5_848 : p5_848.accept 5 ⟨⟨12800000000,15360000000⟩,⟨0,1280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_863 : p5_863.accept 5 ⟨⟨12800000000,15360000000⟩,⟨1280000000,2560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_848_874 : f5_848_874.accept 5 ⟨⟨12800000000,15360000000⟩,⟨0,2560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_848 done_p5_863 (by decide +kernel)
theorem done_f5_817_874 : f5_817_874.accept 5 ⟨⟨10240000000,15360000000⟩,⟨0,2560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_817_843 done_f5_848_874 (by decide +kernel)
theorem done_p5_880 : p5_880.accept 5 ⟨⟨10240000000,12800000000⟩,⟨2560000000,3840000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_895 : p5_895.accept 5 ⟨⟨10240000000,12800000000⟩,⟨3840000000,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_880_906 : f5_880_906.accept 5 ⟨⟨10240000000,12800000000⟩,⟨2560000000,5120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_880 done_p5_895 (by decide +kernel)
theorem done_p5_911 : p5_911.accept 5 ⟨⟨12800000000,15360000000⟩,⟨2560000000,3840000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_926 : p5_926.accept 5 ⟨⟨12800000000,15360000000⟩,⟨3840000000,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_911_937 : f5_911_937.accept 5 ⟨⟨12800000000,15360000000⟩,⟨2560000000,5120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_911 done_p5_926 (by decide +kernel)
theorem done_f5_880_937 : f5_880_937.accept 5 ⟨⟨10240000000,15360000000⟩,⟨2560000000,5120000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_880_906 done_f5_911_937 (by decide +kernel)
theorem done_f5_817_937 : f5_817_937.accept 5 ⟨⟨10240000000,15360000000⟩,⟨0,5120000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_817_874 done_f5_880_937 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
