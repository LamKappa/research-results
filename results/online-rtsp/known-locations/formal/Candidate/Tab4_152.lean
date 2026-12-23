import Candidate.Sheet4_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_19818 : p4_19818.accept 4 ⟨⟨92160000000,94720000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19833 : p4_19833.accept 4 ⟨⟨94720000000,97280000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19818_19849 : f4_19818_19849.accept 4 ⟨⟨92160000000,97280000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_19818 done_p4_19833 (by decide +kernel)
theorem done_p4_19855 : p4_19855.accept 4 ⟨⟨92160000000,94720000000⟩,⟨230400000000,232960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19868 : p4_19868.accept 4 ⟨⟨92160000000,94720000000⟩,⟨232960000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19855_19879 : f4_19855_19879.accept 4 ⟨⟨92160000000,94720000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_19855 done_p4_19868 (by decide +kernel)
theorem done_p4_19883 : p4_19883.accept 4 ⟨⟨94720000000,97280000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19855_19896 : f4_19855_19896.accept 4 ⟨⟨92160000000,97280000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_19855_19879 done_p4_19883 (by decide +kernel)
theorem done_f4_19818_19896 : f4_19818_19896.accept 4 ⟨⟨92160000000,97280000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_19818_19849 done_f4_19855_19896 (by decide +kernel)
theorem done_p4_19903 : p4_19903.accept 4 ⟨⟨97280000000,99840000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19929 : p4_19929.accept 4 ⟨⟨99840000000,102400000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19903_19942 : f4_19903_19942.accept 4 ⟨⟨97280000000,102400000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_19903 done_p4_19929 (by decide +kernel)
theorem done_p4_19946 : p4_19946.accept 4 ⟨⟨97280000000,102400000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19903_19969 : f4_19903_19969.accept 4 ⟨⟨97280000000,102400000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_19903_19942 done_p4_19946 (by decide +kernel)
theorem done_f4_19818_19969 : f4_19818_19969.accept 4 ⟨⟨92160000000,102400000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_19818_19896 done_f4_19903_19969 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
