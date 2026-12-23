import Candidate.Sheet3_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_571 : p3_571.accept 3 ⟨⟨10240000000,15360000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_586 : p3_586.accept 3 ⟨⟨10240000000,15360000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_571_597 : f3_571_597.accept 3 ⟨⟨10240000000,15360000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_571 done_p3_586 (by decide +kernel)
theorem done_p3_602 : p3_602.accept 3 ⟨⟨15360000000,20480000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_619 : p3_619.accept 3 ⟨⟨15360000000,20480000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_602_630 : f3_602_630.accept 3 ⟨⟨15360000000,20480000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_602 done_p3_619 (by decide +kernel)
theorem done_f3_571_630 : f3_571_630.accept 3 ⟨⟨10240000000,20480000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_571_597 done_f3_602_630 (by decide +kernel)
theorem done_p3_636 : p3_636.accept 3 ⟨⟨10240000000,15360000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_651 : p3_651.accept 3 ⟨⟨10240000000,15360000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_636_662 : f3_636_662.accept 3 ⟨⟨10240000000,15360000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_636 done_p3_651 (by decide +kernel)
theorem done_p3_667 : p3_667.accept 3 ⟨⟨15360000000,20480000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_682 : p3_682.accept 3 ⟨⟨15360000000,20480000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_667_695 : f3_667_695.accept 3 ⟨⟨15360000000,20480000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_667 done_p3_682 (by decide +kernel)
theorem done_f3_636_695 : f3_636_695.accept 3 ⟨⟨10240000000,20480000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_636_662 done_f3_667_695 (by decide +kernel)
theorem done_f3_571_695 : f3_571_695.accept 3 ⟨⟨10240000000,20480000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_571_630 done_f3_636_695 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
