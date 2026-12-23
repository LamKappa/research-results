import Candidate.Sheet4_14
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_25531 : p4_25531.accept 4 ⟨⟨122880000000,133120000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_25547 : p4_25547.accept 4 ⟨⟨122880000000,133120000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25531_25558 : f4_25531_25558.accept 4 ⟨⟨122880000000,133120000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_25531 done_p4_25547 (by decide +kernel)
theorem done_p4_25565 : p4_25565.accept 4 ⟨⟨133120000000,143360000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_25586 : p4_25586.accept 4 ⟨⟨133120000000,143360000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25565_25601 : f4_25565_25601.accept 4 ⟨⟨133120000000,143360000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_25565 done_p4_25586 (by decide +kernel)
theorem done_f4_25531_25601 : f4_25531_25601.accept 4 ⟨⟨122880000000,143360000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_25531_25558 done_f4_25565_25601 (by decide +kernel)
theorem done_p4_25607 : p4_25607.accept 4 ⟨⟨122880000000,133120000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_25622 : p4_25622.accept 4 ⟨⟨122880000000,133120000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25607_25633 : f4_25607_25633.accept 4 ⟨⟨122880000000,133120000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_25607 done_p4_25622 (by decide +kernel)
theorem done_p4_25638 : p4_25638.accept 4 ⟨⟨133120000000,143360000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_25653 : p4_25653.accept 4 ⟨⟨133120000000,143360000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25638_25662 : f4_25638_25662.accept 4 ⟨⟨133120000000,143360000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_25638 done_p4_25653 (by decide +kernel)
theorem done_f4_25607_25662 : f4_25607_25662.accept 4 ⟨⟨122880000000,143360000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_25607_25633 done_f4_25638_25662 (by decide +kernel)
theorem done_f4_25531_25662 : f4_25531_25662.accept 4 ⟨⟨122880000000,143360000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_25531_25601 done_f4_25607_25662 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
