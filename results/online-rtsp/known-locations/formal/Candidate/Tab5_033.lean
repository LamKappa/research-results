import Candidate.Sheet5_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_4184 : p5_4184.accept 5 ⟨⟨10240000000,15360000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4199 : p5_4199.accept 5 ⟨⟨10240000000,15360000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4184_4210 : f5_4184_4210.accept 5 ⟨⟨10240000000,15360000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4184 done_p5_4199 (by decide +kernel)
theorem done_p5_4215 : p5_4215.accept 5 ⟨⟨15360000000,20480000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4230 : p5_4230.accept 5 ⟨⟨15360000000,20480000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4215_4241 : f5_4215_4241.accept 5 ⟨⟨15360000000,20480000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4215 done_p5_4230 (by decide +kernel)
theorem done_f5_4184_4241 : f5_4184_4241.accept 5 ⟨⟨10240000000,20480000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_4184_4210 done_f5_4215_4241 (by decide +kernel)
theorem done_p5_4247 : p5_4247.accept 5 ⟨⟨10240000000,15360000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4262 : p5_4262.accept 5 ⟨⟨10240000000,15360000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4247_4273 : f5_4247_4273.accept 5 ⟨⟨10240000000,15360000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4247 done_p5_4262 (by decide +kernel)
theorem done_p5_4278 : p5_4278.accept 5 ⟨⟨15360000000,20480000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4293 : p5_4293.accept 5 ⟨⟨15360000000,20480000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4278_4304 : f5_4278_4304.accept 5 ⟨⟨15360000000,20480000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4278 done_p5_4293 (by decide +kernel)
theorem done_f5_4247_4304 : f5_4247_4304.accept 5 ⟨⟨10240000000,20480000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_4247_4273 done_f5_4278_4304 (by decide +kernel)
theorem done_f5_4184_4304 : f5_4184_4304.accept 5 ⟨⟨10240000000,20480000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_4184_4241 done_f5_4247_4304 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
