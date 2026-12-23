import Candidate.Sheet4_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_10606 : p4_10606.accept 4 ⟨⟨40960000000,46080000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10615 : p4_10615.accept 4 ⟨⟨46080000000,51200000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10634 : p4_10634.accept 4 ⟨⟨46080000000,48640000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10653 : p4_10653.accept 4 ⟨⟨48640000000,51200000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10634_10657 : f4_10634_10657.accept 4 ⟨⟨46080000000,51200000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_10634 done_p4_10653 (by decide +kernel)
theorem done_f4_10615_10657 : f4_10615_10657.accept 4 ⟨⟨46080000000,51200000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_10615 done_f4_10634_10657 (by decide +kernel)
theorem done_f4_10606_10657 : f4_10606_10657.accept 4 ⟨⟨40960000000,51200000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_10606 done_f4_10615_10657 (by decide +kernel)
theorem done_p4_10661 : p4_10661.accept 4 ⟨⟨40960000000,46080000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10670 : p4_10670.accept 4 ⟨⟨46080000000,51200000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10687 : p4_10687.accept 4 ⟨⟨46080000000,51200000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10670_10702 : f4_10670_10702.accept 4 ⟨⟨46080000000,51200000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_10670 done_p4_10687 (by decide +kernel)
theorem done_f4_10661_10702 : f4_10661_10702.accept 4 ⟨⟨40960000000,51200000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_10661 done_f4_10670_10702 (by decide +kernel)
theorem done_f4_10606_10702 : f4_10606_10702.accept 4 ⟨⟨40960000000,51200000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_10606_10657 done_f4_10661_10702 (by decide +kernel)
theorem done_p4_10708 : p4_10708.accept 4 ⟨⟨51200000000,61440000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10736 : p4_10736.accept 4 ⟨⟨51200000000,61440000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10708_10755 : f4_10708_10755.accept 4 ⟨⟨51200000000,61440000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_10708 done_p4_10736 (by decide +kernel)
theorem done_f4_10606_10755 : f4_10606_10755.accept 4 ⟨⟨40960000000,61440000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_10606_10702 done_f4_10708_10755 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
