import Candidate.Sheet1_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_11657 : p1_11657.accept 1 ⟨⟨81920000000,87040000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11672 : p1_11672.accept 1 ⟨⟨87040000000,92160000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11657_11683 : f1_11657_11683.accept 1 ⟨⟨81920000000,92160000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_11657 done_p1_11672 (by decide +kernel)
theorem done_p1_11688 : p1_11688.accept 1 ⟨⟨81920000000,87040000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11715 : p1_11715.accept 1 ⟨⟨87040000000,92160000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11688_11732 : f1_11688_11732.accept 1 ⟨⟨81920000000,92160000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_11688 done_p1_11715 (by decide +kernel)
theorem done_f1_11657_11732 : f1_11657_11732.accept 1 ⟨⟨81920000000,92160000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_11657_11683 done_f1_11688_11732 (by decide +kernel)
theorem done_p1_11738 : p1_11738.accept 1 ⟨⟨92160000000,102400000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11759 : p1_11759.accept 1 ⟨⟨92160000000,97280000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11782 : p1_11782.accept 1 ⟨⟨97280000000,102400000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11759_11795 : f1_11759_11795.accept 1 ⟨⟨92160000000,102400000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_11759 done_p1_11782 (by decide +kernel)
theorem done_f1_11738_11795 : f1_11738_11795.accept 1 ⟨⟨92160000000,102400000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_11738 done_f1_11759_11795 (by decide +kernel)
theorem done_f1_11657_11795 : f1_11657_11795.accept 1 ⟨⟨81920000000,102400000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_11657_11732 done_f1_11738_11795 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
