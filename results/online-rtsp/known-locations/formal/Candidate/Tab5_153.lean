import Candidate.Sheet5_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_19521 : p5_19521.accept 5 ⟨⟨71680000000,76800000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19536 : p5_19536.accept 5 ⟨⟨71680000000,76800000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19521_19547 : f5_19521_19547.accept 5 ⟨⟨71680000000,76800000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19521 done_p5_19536 (by decide +kernel)
theorem done_p5_19552 : p5_19552.accept 5 ⟨⟨76800000000,81920000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19567 : p5_19567.accept 5 ⟨⟨76800000000,81920000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19552_19578 : f5_19552_19578.accept 5 ⟨⟨76800000000,81920000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19552 done_p5_19567 (by decide +kernel)
theorem done_f5_19521_19578 : f5_19521_19578.accept 5 ⟨⟨71680000000,81920000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_19521_19547 done_f5_19552_19578 (by decide +kernel)
theorem done_p5_19584 : p5_19584.accept 5 ⟨⟨71680000000,76800000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19605 : p5_19605.accept 5 ⟨⟨76800000000,81920000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19584_19619 : f5_19584_19619.accept 5 ⟨⟨71680000000,81920000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_19584 done_p5_19605 (by decide +kernel)
theorem done_f5_19521_19619 : f5_19521_19619.accept 5 ⟨⟨71680000000,81920000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_19521_19578 done_f5_19584_19619 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
