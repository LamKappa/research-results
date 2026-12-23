import Candidate.Sheet4_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_16470 : p4_16470.accept 4 ⟨⟨97280000000,98560000000⟩,⟨168960000000,171520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16496 : p4_16496.accept 4 ⟨⟨98560000000,99840000000⟩,⟨168960000000,171520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16470_16511 : f4_16470_16511.accept 4 ⟨⟨97280000000,99840000000⟩,⟨168960000000,171520000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_16470 done_p4_16496 (by decide +kernel)
theorem done_p4_16516 : p4_16516.accept 4 ⟨⟨97280000000,98560000000⟩,⟨171520000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16526 : p4_16526.accept 4 ⟨⟨98560000000,99840000000⟩,⟨171520000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16516_16540 : f4_16516_16540.accept 4 ⟨⟨97280000000,99840000000⟩,⟨171520000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_16516 done_p4_16526 (by decide +kernel)
theorem done_f4_16470_16540 : f4_16470_16540.accept 4 ⟨⟨97280000000,99840000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_16470_16511 done_f4_16516_16540 (by decide +kernel)
theorem done_p4_16546 : p4_16546.accept 4 ⟨⟨99840000000,102400000000⟩,⟨168960000000,171520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16572 : p4_16572.accept 4 ⟨⟨99840000000,101120000000⟩,⟨171520000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16592 : p4_16592.accept 4 ⟨⟨101120000000,102400000000⟩,⟨171520000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16572_16613 : f4_16572_16613.accept 4 ⟨⟨99840000000,102400000000⟩,⟨171520000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_16572 done_p4_16592 (by decide +kernel)
theorem done_f4_16546_16613 : f4_16546_16613.accept 4 ⟨⟨99840000000,102400000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_16546 done_f4_16572_16613 (by decide +kernel)
theorem done_f4_16470_16613 : f4_16470_16613.accept 4 ⟨⟨97280000000,102400000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_16470_16540 done_f4_16546_16613 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
