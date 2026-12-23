import Candidate.Sheet5_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_19627 : p5_19627.accept 5 ⟨⟨40960000000,51200000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19654 : p5_19654.accept 5 ⟨⟨51200000000,61440000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19671 : p5_19671.accept 5 ⟨⟨51200000000,61440000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19654_19680 : f5_19654_19680.accept 5 ⟨⟨51200000000,61440000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19654 done_p5_19671 (by decide +kernel)
theorem done_f5_19627_19680 : f5_19627_19680.accept 5 ⟨⟨40960000000,61440000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_19627 done_f5_19654_19680 (by decide +kernel)
theorem done_p5_19685 : p5_19685.accept 5 ⟨⟨40960000000,51200000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19700 : p5_19700.accept 5 ⟨⟨51200000000,61440000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19685_19711 : f5_19685_19711.accept 5 ⟨⟨40960000000,61440000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_19685 done_p5_19700 (by decide +kernel)
theorem done_f5_19627_19711 : f5_19627_19711.accept 5 ⟨⟨40960000000,61440000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_19627_19680 done_f5_19685_19711 (by decide +kernel)
theorem done_p5_19718 : p5_19718.accept 5 ⟨⟨61440000000,71680000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19743 : p5_19743.accept 5 ⟨⟨71680000000,81920000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19718_19763 : f5_19718_19763.accept 5 ⟨⟨61440000000,81920000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_19718 done_p5_19743 (by decide +kernel)
theorem done_p5_19768 : p5_19768.accept 5 ⟨⟨61440000000,81920000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19718_19788 : f5_19718_19788.accept 5 ⟨⟨61440000000,81920000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_19718_19763 done_p5_19768 (by decide +kernel)
theorem done_f5_19627_19788 : f5_19627_19788.accept 5 ⟨⟨40960000000,81920000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_19627_19711 done_f5_19718_19788 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
