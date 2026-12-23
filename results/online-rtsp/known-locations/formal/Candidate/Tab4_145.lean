import Candidate.Sheet4_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_18906 : p4_18906.accept 4 ⟨⟨81920000000,87040000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18925 : p4_18925.accept 4 ⟨⟨81920000000,87040000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18906_18936 : f4_18906_18936.accept 4 ⟨⟨81920000000,87040000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_18906 done_p4_18925 (by decide +kernel)
theorem done_p4_18943 : p4_18943.accept 4 ⟨⟨87040000000,89600000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18969 : p4_18969.accept 4 ⟨⟨89600000000,92160000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18943_18988 : f4_18943_18988.accept 4 ⟨⟨87040000000,92160000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_18943 done_p4_18969 (by decide +kernel)
theorem done_p4_18992 : p4_18992.accept 4 ⟨⟨87040000000,89600000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19007 : p4_19007.accept 4 ⟨⟨89600000000,92160000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18992_19027 : f4_18992_19027.accept 4 ⟨⟨87040000000,92160000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_18992 done_p4_19007 (by decide +kernel)
theorem done_f4_18943_19027 : f4_18943_19027.accept 4 ⟨⟨87040000000,92160000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_18943_18988 done_f4_18992_19027 (by decide +kernel)
theorem done_f4_18906_19027 : f4_18906_19027.accept 4 ⟨⟨81920000000,92160000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_18906_18936 done_f4_18943_19027 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
