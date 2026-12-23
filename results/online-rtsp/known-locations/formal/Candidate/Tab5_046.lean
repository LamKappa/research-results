import Candidate.Sheet5_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_5661 : p5_5661.accept 5 ⟨⟨20480000000,23040000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5676 : p5_5676.accept 5 ⟨⟨20480000000,23040000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5661_5687 : f5_5661_5687.accept 5 ⟨⟨20480000000,23040000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5661 done_p5_5676 (by decide +kernel)
theorem done_p5_5692 : p5_5692.accept 5 ⟨⟨23040000000,25600000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5707 : p5_5707.accept 5 ⟨⟨23040000000,25600000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5692_5718 : f5_5692_5718.accept 5 ⟨⟨23040000000,25600000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5692 done_p5_5707 (by decide +kernel)
theorem done_f5_5661_5718 : f5_5661_5718.accept 5 ⟨⟨20480000000,25600000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_5661_5687 done_f5_5692_5718 (by decide +kernel)
theorem done_p5_5724 : p5_5724.accept 5 ⟨⟨20480000000,23040000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5739 : p5_5739.accept 5 ⟨⟨20480000000,23040000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5724_5750 : f5_5724_5750.accept 5 ⟨⟨20480000000,23040000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5724 done_p5_5739 (by decide +kernel)
theorem done_p5_5755 : p5_5755.accept 5 ⟨⟨23040000000,25600000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5770 : p5_5770.accept 5 ⟨⟨23040000000,25600000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5755_5781 : f5_5755_5781.accept 5 ⟨⟨23040000000,25600000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5755 done_p5_5770 (by decide +kernel)
theorem done_f5_5724_5781 : f5_5724_5781.accept 5 ⟨⟨20480000000,25600000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_5724_5750 done_f5_5755_5781 (by decide +kernel)
theorem done_f5_5661_5781 : f5_5661_5781.accept 5 ⟨⟨20480000000,25600000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_5661_5718 done_f5_5724_5781 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
