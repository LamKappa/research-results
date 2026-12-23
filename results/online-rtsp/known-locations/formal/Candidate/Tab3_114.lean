import Candidate.Sheet3_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_14611 : p3_14611.accept 3 ⟨⟨40960000000,51200000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14626 : p3_14626.accept 3 ⟨⟨40960000000,51200000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14611_14637 : f3_14611_14637.accept 3 ⟨⟨40960000000,51200000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_14611 done_p3_14626 (by decide +kernel)
theorem done_p3_14642 : p3_14642.accept 3 ⟨⟨51200000000,61440000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14657 : p3_14657.accept 3 ⟨⟨51200000000,61440000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14642_14668 : f3_14642_14668.accept 3 ⟨⟨51200000000,61440000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_14642 done_p3_14657 (by decide +kernel)
theorem done_f3_14611_14668 : f3_14611_14668.accept 3 ⟨⟨40960000000,61440000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_14611_14637 done_f3_14642_14668 (by decide +kernel)
theorem done_p3_14674 : p3_14674.accept 3 ⟨⟨40960000000,51200000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14689 : p3_14689.accept 3 ⟨⟨40960000000,51200000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14674_14698 : f3_14674_14698.accept 3 ⟨⟨40960000000,51200000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_14674 done_p3_14689 (by decide +kernel)
theorem done_p3_14703 : p3_14703.accept 3 ⟨⟨51200000000,61440000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14674_14717 : f3_14674_14717.accept 3 ⟨⟨40960000000,61440000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_14674_14698 done_p3_14703 (by decide +kernel)
theorem done_f3_14611_14717 : f3_14611_14717.accept 3 ⟨⟨40960000000,61440000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_14611_14668 done_f3_14674_14717 (by decide +kernel)
theorem done_p3_14724 : p3_14724.accept 3 ⟨⟨61440000000,71680000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14750 : p3_14750.accept 3 ⟨⟨71680000000,81920000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14724_14763 : f3_14724_14763.accept 3 ⟨⟨61440000000,81920000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_14724 done_p3_14750 (by decide +kernel)
theorem done_p3_14768 : p3_14768.accept 3 ⟨⟨61440000000,71680000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14783 : p3_14783.accept 3 ⟨⟨71680000000,81920000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14768_14794 : f3_14768_14794.accept 3 ⟨⟨61440000000,81920000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_14768 done_p3_14783 (by decide +kernel)
theorem done_f3_14724_14794 : f3_14724_14794.accept 3 ⟨⟨61440000000,81920000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_14724_14763 done_f3_14768_14794 (by decide +kernel)
theorem done_f3_14611_14794 : f3_14611_14794.accept 3 ⟨⟨40960000000,81920000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_14611_14717 done_f3_14724_14794 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
