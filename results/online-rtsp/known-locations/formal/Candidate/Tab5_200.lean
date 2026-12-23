import Candidate.Sheet5_14
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_25184 : p5_25184.accept 5 ⟨⟨112640000000,117760000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25199 : p5_25199.accept 5 ⟨⟨112640000000,117760000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25184_25210 : f5_25184_25210.accept 5 ⟨⟨112640000000,117760000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25184 done_p5_25199 (by decide +kernel)
theorem done_p5_25215 : p5_25215.accept 5 ⟨⟨117760000000,122880000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25230 : p5_25230.accept 5 ⟨⟨117760000000,122880000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25215_25241 : f5_25215_25241.accept 5 ⟨⟨117760000000,122880000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25215 done_p5_25230 (by decide +kernel)
theorem done_f5_25184_25241 : f5_25184_25241.accept 5 ⟨⟨112640000000,122880000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_25184_25210 done_f5_25215_25241 (by decide +kernel)
theorem done_p5_25247 : p5_25247.accept 5 ⟨⟨112640000000,117760000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25262 : p5_25262.accept 5 ⟨⟨112640000000,117760000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25247_25271 : f5_25247_25271.accept 5 ⟨⟨112640000000,117760000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25247 done_p5_25262 (by decide +kernel)
theorem done_p5_25276 : p5_25276.accept 5 ⟨⟨117760000000,122880000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25291 : p5_25291.accept 5 ⟨⟨117760000000,122880000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25276_25300 : f5_25276_25300.accept 5 ⟨⟨117760000000,122880000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25276 done_p5_25291 (by decide +kernel)
theorem done_f5_25247_25300 : f5_25247_25300.accept 5 ⟨⟨112640000000,122880000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_25247_25271 done_f5_25276_25300 (by decide +kernel)
theorem done_f5_25184_25300 : f5_25184_25300.accept 5 ⟨⟨112640000000,122880000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_25184_25241 done_f5_25247_25300 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
