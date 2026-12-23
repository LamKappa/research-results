import Candidate.Sheet4_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_24592 : p4_24592.accept 4 ⟨⟨102400000000,107520000000⟩,⟨286720000000,291840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24603 : p4_24603.accept 4 ⟨⟨102400000000,107520000000⟩,⟨291840000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24592_24616 : f4_24592_24616.accept 4 ⟨⟨102400000000,107520000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_24592 done_p4_24603 (by decide +kernel)
theorem done_p4_24620 : p4_24620.accept 4 ⟨⟨107520000000,112640000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24592_24631 : f4_24592_24631.accept 4 ⟨⟨102400000000,112640000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_24592_24616 done_p4_24620 (by decide +kernel)
theorem done_p4_24637 : p4_24637.accept 4 ⟨⟨102400000000,112640000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24592_24658 : f4_24592_24658.accept 4 ⟨⟨102400000000,112640000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_24592_24631 done_p4_24637 (by decide +kernel)
theorem done_p4_24664 : p4_24664.accept 4 ⟨⟨112640000000,117760000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24682 : p4_24682.accept 4 ⟨⟨117760000000,122880000000⟩,⟨286720000000,291840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24697 : p4_24697.accept 4 ⟨⟨117760000000,122880000000⟩,⟨291840000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24682_24708 : f4_24682_24708.accept 4 ⟨⟨117760000000,122880000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_24682 done_p4_24697 (by decide +kernel)
theorem done_f4_24664_24708 : f4_24664_24708.accept 4 ⟨⟨112640000000,122880000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_24664 done_f4_24682_24708 (by decide +kernel)
theorem done_p4_24712 : p4_24712.accept 4 ⟨⟨112640000000,117760000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24725 : p4_24725.accept 4 ⟨⟨117760000000,122880000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24712_24747 : f4_24712_24747.accept 4 ⟨⟨112640000000,122880000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_24712 done_p4_24725 (by decide +kernel)
theorem done_f4_24664_24747 : f4_24664_24747.accept 4 ⟨⟨112640000000,122880000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_24664_24708 done_f4_24712_24747 (by decide +kernel)
theorem done_f4_24592_24747 : f4_24592_24747.accept 4 ⟨⟨102400000000,122880000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_24592_24658 done_f4_24664_24747 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
