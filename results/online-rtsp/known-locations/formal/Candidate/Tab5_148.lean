import Candidate.Sheet5_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_18909 : p5_18909.accept 5 ⟨⟨51200000000,56320000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18926 : p5_18926.accept 5 ⟨⟨51200000000,56320000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18909_18937 : f5_18909_18937.accept 5 ⟨⟨51200000000,56320000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18909 done_p5_18926 (by decide +kernel)
theorem done_p5_18942 : p5_18942.accept 5 ⟨⟨56320000000,61440000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18957 : p5_18957.accept 5 ⟨⟨56320000000,61440000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18942_18968 : f5_18942_18968.accept 5 ⟨⟨56320000000,61440000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18942 done_p5_18957 (by decide +kernel)
theorem done_f5_18909_18968 : f5_18909_18968.accept 5 ⟨⟨51200000000,61440000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_18909_18937 done_f5_18942_18968 (by decide +kernel)
theorem done_p5_18974 : p5_18974.accept 5 ⟨⟨51200000000,56320000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19001 : p5_19001.accept 5 ⟨⟨56320000000,61440000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19016 : p5_19016.accept 5 ⟨⟨56320000000,61440000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19001_19027 : f5_19001_19027.accept 5 ⟨⟨56320000000,61440000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19001 done_p5_19016 (by decide +kernel)
theorem done_f5_18974_19027 : f5_18974_19027.accept 5 ⟨⟨51200000000,61440000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_18974 done_f5_19001_19027 (by decide +kernel)
theorem done_f5_18909_19027 : f5_18909_19027.accept 5 ⟨⟨51200000000,61440000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_18909_18968 done_f5_18974_19027 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
