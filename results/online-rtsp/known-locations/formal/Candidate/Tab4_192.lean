import Candidate.Sheet4_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_24964 : p4_24964.accept 4 ⟨⟨133120000000,138240000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24982 : p4_24982.accept 4 ⟨⟨133120000000,138240000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24964_24990 : f4_24964_24990.accept 4 ⟨⟨133120000000,138240000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_24964 done_p4_24982 (by decide +kernel)
theorem done_p4_24995 : p4_24995.accept 4 ⟨⟨138240000000,140800000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_25004 : p4_25004.accept 4 ⟨⟨140800000000,142080000000⟩,⟨245760000000,248320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_25017 : p4_25017.accept 4 ⟨⟨142080000000,143360000000⟩,⟨245760000000,248320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25004_25031 : f4_25004_25031.accept 4 ⟨⟨140800000000,143360000000⟩,⟨245760000000,248320000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_25004 done_p4_25017 (by decide +kernel)
theorem done_p4_25033 : p4_25033.accept 4 ⟨⟨140800000000,143360000000⟩,⟨248320000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25004_25034 : f4_25004_25034.accept 4 ⟨⟨140800000000,143360000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_25004_25031 done_p4_25033 (by decide +kernel)
theorem done_f4_24995_25034 : f4_24995_25034.accept 4 ⟨⟨138240000000,143360000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_24995 done_f4_25004_25034 (by decide +kernel)
theorem done_p4_25038 : p4_25038.accept 4 ⟨⟨138240000000,143360000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24995_25045 : f4_24995_25045.accept 4 ⟨⟨138240000000,143360000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_24995_25034 done_p4_25038 (by decide +kernel)
theorem done_f4_24964_25045 : f4_24964_25045.accept 4 ⟨⟨133120000000,143360000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_24964_24990 done_f4_24995_25045 (by decide +kernel)
theorem done_p4_25051 : p4_25051.accept 4 ⟨⟨133120000000,138240000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_25066 : p4_25066.accept 4 ⟨⟨133120000000,138240000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25051_25077 : f4_25051_25077.accept 4 ⟨⟨133120000000,138240000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_25051 done_p4_25066 (by decide +kernel)
theorem done_p4_25082 : p4_25082.accept 4 ⟨⟨138240000000,143360000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_25051_25094 : f4_25051_25094.accept 4 ⟨⟨133120000000,143360000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_25051_25077 done_p4_25082 (by decide +kernel)
theorem done_f4_24964_25094 : f4_24964_25094.accept 4 ⟨⟨133120000000,143360000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_24964_25045 done_f4_25051_25094 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
