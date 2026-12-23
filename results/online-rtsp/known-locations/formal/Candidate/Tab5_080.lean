import Candidate.Sheet5_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_10093 : p5_10093.accept 5 ⟨⟨30720000000,35840000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10108 : p5_10108.accept 5 ⟨⟨30720000000,35840000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10093_10119 : f5_10093_10119.accept 5 ⟨⟨30720000000,35840000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10093 done_p5_10108 (by decide +kernel)
theorem done_p5_10124 : p5_10124.accept 5 ⟨⟨35840000000,40960000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10139 : p5_10139.accept 5 ⟨⟨35840000000,40960000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10124_10148 : f5_10124_10148.accept 5 ⟨⟨35840000000,40960000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10124 done_p5_10139 (by decide +kernel)
theorem done_f5_10093_10148 : f5_10093_10148.accept 5 ⟨⟨30720000000,40960000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_10093_10119 done_f5_10124_10148 (by decide +kernel)
theorem done_p5_10154 : p5_10154.accept 5 ⟨⟨30720000000,35840000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10169 : p5_10169.accept 5 ⟨⟨30720000000,35840000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10154_10180 : f5_10154_10180.accept 5 ⟨⟨30720000000,35840000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10154 done_p5_10169 (by decide +kernel)
theorem done_p5_10184 : p5_10184.accept 5 ⟨⟨35840000000,40960000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10198 : p5_10198.accept 5 ⟨⟨35840000000,40960000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10184_10209 : f5_10184_10209.accept 5 ⟨⟨35840000000,40960000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10184 done_p5_10198 (by decide +kernel)
theorem done_f5_10154_10209 : f5_10154_10209.accept 5 ⟨⟨30720000000,40960000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_10154_10180 done_f5_10184_10209 (by decide +kernel)
theorem done_f5_10093_10209 : f5_10093_10209.accept 5 ⟨⟨30720000000,40960000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_10093_10148 done_f5_10154_10209 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
