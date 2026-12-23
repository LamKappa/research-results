import Candidate.Sheet5_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_7709 : p5_7709.accept 5 ⟨⟨20480000000,23040000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7724 : p5_7724.accept 5 ⟨⟨20480000000,23040000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7709_7735 : f5_7709_7735.accept 5 ⟨⟨20480000000,23040000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7709 done_p5_7724 (by decide +kernel)
theorem done_p5_7740 : p5_7740.accept 5 ⟨⟨23040000000,25600000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7755 : p5_7755.accept 5 ⟨⟨23040000000,25600000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7740_7766 : f5_7740_7766.accept 5 ⟨⟨23040000000,25600000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7740 done_p5_7755 (by decide +kernel)
theorem done_f5_7709_7766 : f5_7709_7766.accept 5 ⟨⟨20480000000,25600000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_7709_7735 done_f5_7740_7766 (by decide +kernel)
theorem done_p5_7772 : p5_7772.accept 5 ⟨⟨20480000000,23040000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7793 : p5_7793.accept 5 ⟨⟨23040000000,25600000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7772_7805 : f5_7772_7805.accept 5 ⟨⟨20480000000,25600000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_7772 done_p5_7793 (by decide +kernel)
theorem done_f5_7709_7805 : f5_7709_7805.accept 5 ⟨⟨20480000000,25600000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_7709_7766 done_f5_7772_7805 (by decide +kernel)
theorem done_p5_7812 : p5_7812.accept 5 ⟨⟨25600000000,28160000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7839 : p5_7839.accept 5 ⟨⟨28160000000,30720000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7812_7857 : f5_7812_7857.accept 5 ⟨⟨25600000000,30720000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_7812 done_p5_7839 (by decide +kernel)
theorem done_p5_7862 : p5_7862.accept 5 ⟨⟨25600000000,28160000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7877 : p5_7877.accept 5 ⟨⟨28160000000,30720000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7862_7888 : f5_7862_7888.accept 5 ⟨⟨25600000000,30720000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_7862 done_p5_7877 (by decide +kernel)
theorem done_f5_7812_7888 : f5_7812_7888.accept 5 ⟨⟨25600000000,30720000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_7812_7857 done_f5_7862_7888 (by decide +kernel)
theorem done_f5_7709_7888 : f5_7709_7888.accept 5 ⟨⟨20480000000,30720000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_7709_7805 done_f5_7812_7888 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
