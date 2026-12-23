import Candidate.Sheet4_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_20861 : p4_20861.accept 4 ⟨⟨112640000000,115200000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20879 : p4_20879.accept 4 ⟨⟨115200000000,117760000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20861_20890 : f4_20861_20890.accept 4 ⟨⟨112640000000,117760000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_20861 done_p4_20879 (by decide +kernel)
theorem done_p4_20896 : p4_20896.accept 4 ⟨⟨112640000000,115200000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20917 : p4_20917.accept 4 ⟨⟨115200000000,117760000000⟩,⟨230400000000,232960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20930 : p4_20930.accept 4 ⟨⟨115200000000,117760000000⟩,⟨232960000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20917_20941 : f4_20917_20941.accept 4 ⟨⟨115200000000,117760000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_20917 done_p4_20930 (by decide +kernel)
theorem done_f4_20896_20941 : f4_20896_20941.accept 4 ⟨⟨112640000000,117760000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_20896 done_f4_20917_20941 (by decide +kernel)
theorem done_f4_20861_20941 : f4_20861_20941.accept 4 ⟨⟨112640000000,117760000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_20861_20890 done_f4_20896_20941 (by decide +kernel)
theorem done_p4_20945 : p4_20945.accept 4 ⟨⟨117760000000,122880000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20861_20968 : f4_20861_20968.accept 4 ⟨⟨112640000000,122880000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_20861_20941 done_p4_20945 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
