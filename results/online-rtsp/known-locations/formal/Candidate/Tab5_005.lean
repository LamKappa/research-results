import Candidate.Sheet5_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_642 : p5_642.accept 5 ⟨⟨5120000000,10240000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_657 : p5_657.accept 5 ⟨⟨5120000000,10240000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_642_668 : f5_642_668.accept 5 ⟨⟨5120000000,10240000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_642 done_p5_657 (by decide +kernel)
theorem done_p5_673 : p5_673.accept 5 ⟨⟨5120000000,10240000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_688 : p5_688.accept 5 ⟨⟨5120000000,10240000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_673_699 : f5_673_699.accept 5 ⟨⟨5120000000,10240000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_673 done_p5_688 (by decide +kernel)
theorem done_f5_642_699 : f5_642_699.accept 5 ⟨⟨5120000000,10240000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_642_668 done_f5_673_699 (by decide +kernel)
theorem done_p5_705 : p5_705.accept 5 ⟨⟨5120000000,10240000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_725 : p5_725.accept 5 ⟨⟨5120000000,10240000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_705_736 : f5_705_736.accept 5 ⟨⟨5120000000,10240000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_705 done_p5_725 (by decide +kernel)
theorem done_f5_642_736 : f5_642_736.accept 5 ⟨⟨5120000000,10240000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_642_699 done_f5_705_736 (by decide +kernel)
theorem done_p5_742 : p5_742.accept 5 ⟨⟨5120000000,10240000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_757 : p5_757.accept 5 ⟨⟨5120000000,10240000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_742_768 : f5_742_768.accept 5 ⟨⟨5120000000,10240000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_742 done_p5_757 (by decide +kernel)
theorem done_p5_773 : p5_773.accept 5 ⟨⟨5120000000,10240000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_792 : p5_792.accept 5 ⟨⟨5120000000,10240000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_773_803 : f5_773_803.accept 5 ⟨⟨5120000000,10240000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_773 done_p5_792 (by decide +kernel)
theorem done_f5_742_803 : f5_742_803.accept 5 ⟨⟨5120000000,10240000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_742_768 done_f5_773_803 (by decide +kernel)
theorem done_f5_642_803 : f5_642_803.accept 5 ⟨⟨5120000000,10240000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_642_736 done_f5_742_803 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
