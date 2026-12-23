import Candidate.Sheet1_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_2945 : p1_2945.accept 1 ⟨⟨25600000000,26880000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2963 : p1_2963.accept 1 ⟨⟨26880000000,28160000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2945_2976 : f1_2945_2976.accept 1 ⟨⟨25600000000,28160000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_2945 done_p1_2963 (by decide +kernel)
theorem done_p1_2980 : p1_2980.accept 1 ⟨⟨25600000000,28160000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2945_2991 : f1_2945_2991.accept 1 ⟨⟨25600000000,28160000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_2945_2976 done_p1_2980 (by decide +kernel)
theorem done_p1_2998 : p1_2998.accept 1 ⟨⟨28160000000,29440000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3021 : p1_3021.accept 1 ⟨⟨29440000000,30720000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2998_3035 : f1_2998_3035.accept 1 ⟨⟨28160000000,30720000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_2998 done_p1_3021 (by decide +kernel)
theorem done_p1_3039 : p1_3039.accept 1 ⟨⟨28160000000,29440000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3048 : p1_3048.accept 1 ⟨⟨29440000000,30720000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3039_3064 : f1_3039_3064.accept 1 ⟨⟨28160000000,30720000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_3039 done_p1_3048 (by decide +kernel)
theorem done_f1_2998_3064 : f1_2998_3064.accept 1 ⟨⟨28160000000,30720000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_2998_3035 done_f1_3039_3064 (by decide +kernel)
theorem done_f1_2945_3064 : f1_2945_3064.accept 1 ⟨⟨25600000000,30720000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_2945_2991 done_f1_2998_3064 (by decide +kernel)
theorem done_p1_3070 : p1_3070.accept 1 ⟨⟨25600000000,28160000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3097 : p1_3097.accept 1 ⟨⟨28160000000,30720000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3112 : p1_3112.accept 1 ⟨⟨28160000000,30720000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3097_3123 : f1_3097_3123.accept 1 ⟨⟨28160000000,30720000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_3097 done_p1_3112 (by decide +kernel)
theorem done_f1_3070_3123 : f1_3070_3123.accept 1 ⟨⟨25600000000,30720000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_3070 done_f1_3097_3123 (by decide +kernel)
theorem done_f1_2945_3123 : f1_2945_3123.accept 1 ⟨⟨25600000000,30720000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_2945_3064 done_f1_3070_3123 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
