import Candidate.Sheet5_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_1808 : p5_1808.accept 5 ⟨⟨10240000000,12800000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1829 : p5_1829.accept 5 ⟨⟨12800000000,15360000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1844 : p5_1844.accept 5 ⟨⟨12800000000,15360000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1829_1855 : f5_1829_1855.accept 5 ⟨⟨12800000000,15360000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1829 done_p5_1844 (by decide +kernel)
theorem done_f5_1808_1855 : f5_1808_1855.accept 5 ⟨⟨10240000000,15360000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_1808 done_f5_1829_1855 (by decide +kernel)
theorem done_p5_1859 : p5_1859.accept 5 ⟨⟨10240000000,12800000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1880 : p5_1880.accept 5 ⟨⟨12800000000,15360000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1895 : p5_1895.accept 5 ⟨⟨12800000000,15360000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1880_1906 : f5_1880_1906.accept 5 ⟨⟨12800000000,15360000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1880 done_p5_1895 (by decide +kernel)
theorem done_f5_1859_1906 : f5_1859_1906.accept 5 ⟨⟨10240000000,15360000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_1859 done_f5_1880_1906 (by decide +kernel)
theorem done_f5_1808_1906 : f5_1808_1906.accept 5 ⟨⟨10240000000,15360000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_1808_1855 done_f5_1859_1906 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
