import Candidate.Sheet5_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_11124 : p5_11124.accept 5 ⟨⟨40960000000,43520000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11139 : p5_11139.accept 5 ⟨⟨40960000000,43520000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11124_11150 : f5_11124_11150.accept 5 ⟨⟨40960000000,43520000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11124 done_p5_11139 (by decide +kernel)
theorem done_p5_11155 : p5_11155.accept 5 ⟨⟨43520000000,46080000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11170 : p5_11170.accept 5 ⟨⟨43520000000,46080000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11155_11181 : f5_11155_11181.accept 5 ⟨⟨43520000000,46080000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11155 done_p5_11170 (by decide +kernel)
theorem done_f5_11124_11181 : f5_11124_11181.accept 5 ⟨⟨40960000000,46080000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_11124_11150 done_f5_11155_11181 (by decide +kernel)
theorem done_p5_11187 : p5_11187.accept 5 ⟨⟨40960000000,43520000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11202 : p5_11202.accept 5 ⟨⟨40960000000,43520000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11187_11213 : f5_11187_11213.accept 5 ⟨⟨40960000000,43520000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11187 done_p5_11202 (by decide +kernel)
theorem done_p5_11218 : p5_11218.accept 5 ⟨⟨43520000000,46080000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11233 : p5_11233.accept 5 ⟨⟨43520000000,46080000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11218_11244 : f5_11218_11244.accept 5 ⟨⟨43520000000,46080000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11218 done_p5_11233 (by decide +kernel)
theorem done_f5_11187_11244 : f5_11187_11244.accept 5 ⟨⟨40960000000,46080000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_11187_11213 done_f5_11218_11244 (by decide +kernel)
theorem done_f5_11124_11244 : f5_11124_11244.accept 5 ⟨⟨40960000000,46080000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_11124_11181 done_f5_11187_11244 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
