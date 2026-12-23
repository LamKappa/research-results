import Candidate.Sheet2_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_10194 : p2_10194.accept 2 ⟨⟨122880000000,133120000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_10211 : p2_10211.accept 2 ⟨⟨122880000000,133120000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_10194_10220 : f2_10194_10220.accept 2 ⟨⟨122880000000,133120000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_10194 done_p2_10211 (by decide +kernel)
theorem done_p2_10223 : p2_10223.accept 2 ⟨⟨133120000000,143360000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_10194_10227 : f2_10194_10227.accept 2 ⟨⟨122880000000,143360000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_10194_10220 done_p2_10223 (by decide +kernel)
theorem done_p2_10231 : p2_10231.accept 2 ⟨⟨122880000000,143360000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_10194_10244 : f2_10194_10244.accept 2 ⟨⟨122880000000,143360000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_10194_10227 done_p2_10231 (by decide +kernel)
theorem done_p2_10249 : p2_10249.accept 2 ⟨⟨143360000000,163840000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_10194_10263 : f2_10194_10263.accept 2 ⟨⟨122880000000,163840000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_10194_10244 done_p2_10249 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
