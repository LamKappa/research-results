import Candidate.Sheet5_14
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_24688 : p5_24688.accept 5 ⟨⟨81920000000,87040000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24703 : p5_24703.accept 5 ⟨⟨81920000000,87040000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24688_24714 : f5_24688_24714.accept 5 ⟨⟨81920000000,87040000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24688 done_p5_24703 (by decide +kernel)
theorem done_p5_24719 : p5_24719.accept 5 ⟨⟨87040000000,92160000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24734 : p5_24734.accept 5 ⟨⟨87040000000,92160000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24719_24745 : f5_24719_24745.accept 5 ⟨⟨87040000000,92160000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24719 done_p5_24734 (by decide +kernel)
theorem done_f5_24688_24745 : f5_24688_24745.accept 5 ⟨⟨81920000000,92160000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_24688_24714 done_f5_24719_24745 (by decide +kernel)
theorem done_p5_24751 : p5_24751.accept 5 ⟨⟨81920000000,87040000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24766 : p5_24766.accept 5 ⟨⟨81920000000,87040000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24751_24777 : f5_24751_24777.accept 5 ⟨⟨81920000000,87040000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24751 done_p5_24766 (by decide +kernel)
theorem done_p5_24782 : p5_24782.accept 5 ⟨⟨87040000000,92160000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24797 : p5_24797.accept 5 ⟨⟨87040000000,92160000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24782_24808 : f5_24782_24808.accept 5 ⟨⟨87040000000,92160000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24782 done_p5_24797 (by decide +kernel)
theorem done_f5_24751_24808 : f5_24751_24808.accept 5 ⟨⟨81920000000,92160000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_24751_24777 done_f5_24782_24808 (by decide +kernel)
theorem done_f5_24688_24808 : f5_24688_24808.accept 5 ⟨⟨81920000000,92160000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_24688_24745 done_f5_24751_24808 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
