import Candidate.Sheet3_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_3115 : p3_3115.accept 3 ⟨⟨35840000000,38400000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3142 : p3_3142.accept 3 ⟨⟨38400000000,40960000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3115_3159 : f3_3115_3159.accept 3 ⟨⟨35840000000,40960000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_3115 done_p3_3142 (by decide +kernel)
theorem done_p3_3166 : p3_3166.accept 3 ⟨⟨35840000000,38400000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3189 : p3_3189.accept 3 ⟨⟨35840000000,38400000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3166_3205 : f3_3166_3205.accept 3 ⟨⟨35840000000,38400000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_3166 done_p3_3189 (by decide +kernel)
theorem done_p3_3211 : p3_3211.accept 3 ⟨⟨38400000000,40960000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3234 : p3_3234.accept 3 ⟨⟨38400000000,39680000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3251 : p3_3251.accept 3 ⟨⟨39680000000,40960000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3234_3262 : f3_3234_3262.accept 3 ⟨⟨38400000000,40960000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_3234 done_p3_3251 (by decide +kernel)
theorem done_f3_3211_3262 : f3_3211_3262.accept 3 ⟨⟨38400000000,40960000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_3211 done_f3_3234_3262 (by decide +kernel)
theorem done_f3_3166_3262 : f3_3166_3262.accept 3 ⟨⟨35840000000,40960000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_3166_3205 done_f3_3211_3262 (by decide +kernel)
theorem done_f3_3115_3262 : f3_3115_3262.accept 3 ⟨⟨35840000000,40960000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_3115_3159 done_f3_3166_3262 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
