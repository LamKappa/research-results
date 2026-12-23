import Candidate.Sheet4_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_24338 : p4_24338.accept 4 ⟨⟨92160000000,97280000000⟩,⟨286720000000,291840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24353 : p4_24353.accept 4 ⟨⟨92160000000,97280000000⟩,⟨291840000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24338_24364 : f4_24338_24364.accept 4 ⟨⟨92160000000,97280000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_24338 done_p4_24353 (by decide +kernel)
theorem done_p4_24369 : p4_24369.accept 4 ⟨⟨97280000000,102400000000⟩,⟨286720000000,291840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24392 : p4_24392.accept 4 ⟨⟨97280000000,102400000000⟩,⟨291840000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24369_24413 : f4_24369_24413.accept 4 ⟨⟨97280000000,102400000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_24369 done_p4_24392 (by decide +kernel)
theorem done_f4_24338_24413 : f4_24338_24413.accept 4 ⟨⟨92160000000,102400000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_24338_24364 done_f4_24369_24413 (by decide +kernel)
theorem done_p4_24419 : p4_24419.accept 4 ⟨⟨92160000000,97280000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24440 : p4_24440.accept 4 ⟨⟨97280000000,102400000000⟩,⟨296960000000,302080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24455 : p4_24455.accept 4 ⟨⟨97280000000,102400000000⟩,⟨302080000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24440_24464 : f4_24440_24464.accept 4 ⟨⟨97280000000,102400000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_24440 done_p4_24455 (by decide +kernel)
theorem done_f4_24419_24464 : f4_24419_24464.accept 4 ⟨⟨92160000000,102400000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_24419 done_f4_24440_24464 (by decide +kernel)
theorem done_f4_24338_24464 : f4_24338_24464.accept 4 ⟨⟨92160000000,102400000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_24338_24413 done_f4_24419_24464 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
