import Candidate.Sheet5_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_14753 : p5_14753.accept 5 ⟨⟨61440000000,64000000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14768 : p5_14768.accept 5 ⟨⟨61440000000,64000000000⟩,⟨94720000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14753_14779 : f5_14753_14779.accept 5 ⟨⟨61440000000,64000000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14753 done_p5_14768 (by decide +kernel)
theorem done_p5_14784 : p5_14784.accept 5 ⟨⟨64000000000,66560000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14799 : p5_14799.accept 5 ⟨⟨64000000000,66560000000⟩,⟨94720000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14784_14810 : f5_14784_14810.accept 5 ⟨⟨64000000000,66560000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14784 done_p5_14799 (by decide +kernel)
theorem done_f5_14753_14810 : f5_14753_14810.accept 5 ⟨⟨61440000000,66560000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_14753_14779 done_f5_14784_14810 (by decide +kernel)
theorem done_p5_14816 : p5_14816.accept 5 ⟨⟨61440000000,64000000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14835 : p5_14835.accept 5 ⟨⟨64000000000,66560000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14816_14851 : f5_14816_14851.accept 5 ⟨⟨61440000000,66560000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_14816 done_p5_14835 (by decide +kernel)
theorem done_f5_14753_14851 : f5_14753_14851.accept 5 ⟨⟨61440000000,66560000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_14753_14810 done_f5_14816_14851 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
