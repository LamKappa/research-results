import Candidate.Sheet4_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_19159 : p4_19159.accept 4 ⟨⟨92160000000,94720000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19173 : p4_19173.accept 4 ⟨⟨94720000000,97280000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19159_19192 : f4_19159_19192.accept 4 ⟨⟨92160000000,97280000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_19159 done_p4_19173 (by decide +kernel)
theorem done_p4_19198 : p4_19198.accept 4 ⟨⟨92160000000,94720000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19221 : p4_19221.accept 4 ⟨⟨94720000000,97280000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19198_19225 : f4_19198_19225.accept 4 ⟨⟨92160000000,97280000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_19198 done_p4_19221 (by decide +kernel)
theorem done_f4_19159_19225 : f4_19159_19225.accept 4 ⟨⟨92160000000,97280000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_19159_19192 done_f4_19198_19225 (by decide +kernel)
theorem done_p4_19232 : p4_19232.accept 4 ⟨⟨97280000000,99840000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19255 : p4_19255.accept 4 ⟨⟨99840000000,102400000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19232_19269 : f4_19232_19269.accept 4 ⟨⟨97280000000,102400000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_19232 done_p4_19255 (by decide +kernel)
theorem done_p4_19275 : p4_19275.accept 4 ⟨⟨97280000000,99840000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19294 : p4_19294.accept 4 ⟨⟨99840000000,102400000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19275_19304 : f4_19275_19304.accept 4 ⟨⟨97280000000,102400000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_19275 done_p4_19294 (by decide +kernel)
theorem done_f4_19232_19304 : f4_19232_19304.accept 4 ⟨⟨97280000000,102400000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_19232_19269 done_f4_19275_19304 (by decide +kernel)
theorem done_f4_19159_19304 : f4_19159_19304.accept 4 ⟨⟨92160000000,102400000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_19159_19225 done_f4_19232_19304 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
