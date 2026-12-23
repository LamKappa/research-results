import Candidate.Sheet3_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_14477 : p3_14477.accept 3 ⟨⟨61440000000,71680000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14490 : p3_14490.accept 3 ⟨⟨61440000000,71680000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14477_14501 : f3_14477_14501.accept 3 ⟨⟨61440000000,71680000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_14477 done_p3_14490 (by decide +kernel)
theorem done_p3_14507 : p3_14507.accept 3 ⟨⟨71680000000,81920000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14527 : p3_14527.accept 3 ⟨⟨71680000000,81920000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14507_14546 : f3_14507_14546.accept 3 ⟨⟨71680000000,81920000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_14507 done_p3_14527 (by decide +kernel)
theorem done_f3_14477_14546 : f3_14477_14546.accept 3 ⟨⟨61440000000,81920000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_14477_14501 done_f3_14507_14546 (by decide +kernel)
theorem done_p3_14552 : p3_14552.accept 3 ⟨⟨61440000000,71680000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14567 : p3_14567.accept 3 ⟨⟨61440000000,71680000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14552_14578 : f3_14552_14578.accept 3 ⟨⟨61440000000,71680000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_14552 done_p3_14567 (by decide +kernel)
theorem done_p3_14582 : p3_14582.accept 3 ⟨⟨71680000000,81920000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14552_14603 : f3_14552_14603.accept 3 ⟨⟨61440000000,81920000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_14552_14578 done_p3_14582 (by decide +kernel)
theorem done_f3_14477_14603 : f3_14477_14603.accept 3 ⟨⟨61440000000,81920000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_14477_14546 done_f3_14552_14603 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
