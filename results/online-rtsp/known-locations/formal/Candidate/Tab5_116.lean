import Candidate.Sheet5_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_14858 : p5_14858.accept 5 ⟨⟨66560000000,69120000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14873 : p5_14873.accept 5 ⟨⟨66560000000,69120000000⟩,⟨94720000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14858_14884 : f5_14858_14884.accept 5 ⟨⟨66560000000,69120000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14858 done_p5_14873 (by decide +kernel)
theorem done_p5_14889 : p5_14889.accept 5 ⟨⟨69120000000,71680000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14904 : p5_14904.accept 5 ⟨⟨69120000000,71680000000⟩,⟨94720000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14889_14915 : f5_14889_14915.accept 5 ⟨⟨69120000000,71680000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14889 done_p5_14904 (by decide +kernel)
theorem done_f5_14858_14915 : f5_14858_14915.accept 5 ⟨⟨66560000000,71680000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_14858_14884 done_f5_14889_14915 (by decide +kernel)
theorem done_p5_14921 : p5_14921.accept 5 ⟨⟨66560000000,69120000000⟩,⟨97280000000,99840000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14936 : p5_14936.accept 5 ⟨⟨66560000000,69120000000⟩,⟨99840000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14921_14947 : f5_14921_14947.accept 5 ⟨⟨66560000000,69120000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14921 done_p5_14936 (by decide +kernel)
theorem done_p5_14952 : p5_14952.accept 5 ⟨⟨69120000000,71680000000⟩,⟨97280000000,99840000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14967 : p5_14967.accept 5 ⟨⟨69120000000,71680000000⟩,⟨99840000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14952_14978 : f5_14952_14978.accept 5 ⟨⟨69120000000,71680000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14952 done_p5_14967 (by decide +kernel)
theorem done_f5_14921_14978 : f5_14921_14978.accept 5 ⟨⟨66560000000,71680000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_14921_14947 done_f5_14952_14978 (by decide +kernel)
theorem done_f5_14858_14978 : f5_14858_14978.accept 5 ⟨⟨66560000000,71680000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_14858_14915 done_f5_14921_14978 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
