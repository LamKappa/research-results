import Candidate.Sheet3_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_1725 : p3_1725.accept 3 ⟨⟨10240000000,15360000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1740 : p3_1740.accept 3 ⟨⟨10240000000,15360000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1725_1751 : f3_1725_1751.accept 3 ⟨⟨10240000000,15360000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1725 done_p3_1740 (by decide +kernel)
theorem done_p3_1756 : p3_1756.accept 3 ⟨⟨15360000000,20480000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1771 : p3_1771.accept 3 ⟨⟨15360000000,20480000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1756_1782 : f3_1756_1782.accept 3 ⟨⟨15360000000,20480000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1756 done_p3_1771 (by decide +kernel)
theorem done_f3_1725_1782 : f3_1725_1782.accept 3 ⟨⟨10240000000,20480000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_1725_1751 done_f3_1756_1782 (by decide +kernel)
theorem done_p3_1788 : p3_1788.accept 3 ⟨⟨10240000000,15360000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1803 : p3_1803.accept 3 ⟨⟨10240000000,15360000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1788_1814 : f3_1788_1814.accept 3 ⟨⟨10240000000,15360000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1788 done_p3_1803 (by decide +kernel)
theorem done_p3_1819 : p3_1819.accept 3 ⟨⟨15360000000,20480000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1834 : p3_1834.accept 3 ⟨⟨15360000000,20480000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1819_1849 : f3_1819_1849.accept 3 ⟨⟨15360000000,20480000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1819 done_p3_1834 (by decide +kernel)
theorem done_f3_1788_1849 : f3_1788_1849.accept 3 ⟨⟨10240000000,20480000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_1788_1814 done_f3_1819_1849 (by decide +kernel)
theorem done_f3_1725_1849 : f3_1725_1849.accept 3 ⟨⟨10240000000,20480000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_1725_1782 done_f3_1788_1849 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
