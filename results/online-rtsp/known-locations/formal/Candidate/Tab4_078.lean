import Candidate.Sheet4_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_10150 : p4_10150.accept 4 ⟨⟨71680000000,76800000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10165 : p4_10165.accept 4 ⟨⟨71680000000,76800000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10150_10176 : f4_10150_10176.accept 4 ⟨⟨71680000000,76800000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_10150 done_p4_10165 (by decide +kernel)
theorem done_p4_10181 : p4_10181.accept 4 ⟨⟨76800000000,81920000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10200 : p4_10200.accept 4 ⟨⟨76800000000,79360000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10220 : p4_10220.accept 4 ⟨⟨79360000000,81920000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10200_10233 : f4_10200_10233.accept 4 ⟨⟨76800000000,81920000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_10200 done_p4_10220 (by decide +kernel)
theorem done_f4_10181_10233 : f4_10181_10233.accept 4 ⟨⟨76800000000,81920000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_10181 done_f4_10200_10233 (by decide +kernel)
theorem done_f4_10150_10233 : f4_10150_10233.accept 4 ⟨⟨71680000000,81920000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_10150_10176 done_f4_10181_10233 (by decide +kernel)
theorem done_p4_10238 : p4_10238.accept 4 ⟨⟨71680000000,76800000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10260 : p4_10260.accept 4 ⟨⟨76800000000,79360000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10269 : p4_10269.accept 4 ⟨⟨79360000000,81920000000⟩,⟨215040000000,217600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10282 : p4_10282.accept 4 ⟨⟨79360000000,81920000000⟩,⟨217600000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10269_10293 : f4_10269_10293.accept 4 ⟨⟨79360000000,81920000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_10269 done_p4_10282 (by decide +kernel)
theorem done_f4_10260_10293 : f4_10260_10293.accept 4 ⟨⟨76800000000,81920000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_10260 done_f4_10269_10293 (by decide +kernel)
theorem done_p4_10297 : p4_10297.accept 4 ⟨⟨76800000000,81920000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10260_10318 : f4_10260_10318.accept 4 ⟨⟨76800000000,81920000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_10260_10293 done_p4_10297 (by decide +kernel)
theorem done_f4_10238_10318 : f4_10238_10318.accept 4 ⟨⟨71680000000,81920000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_10238 done_f4_10260_10318 (by decide +kernel)
theorem done_f4_10150_10318 : f4_10150_10318.accept 4 ⟨⟨71680000000,81920000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_10150_10233 done_f4_10238_10318 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
