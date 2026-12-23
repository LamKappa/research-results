import Candidate.Sheet4_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_17921 : p4_17921.accept 4 ⟨⟨112640000000,117760000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17936 : p4_17936.accept 4 ⟨⟨112640000000,117760000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17921_17951 : f4_17921_17951.accept 4 ⟨⟨112640000000,117760000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_17921 done_p4_17936 (by decide +kernel)
theorem done_p4_17956 : p4_17956.accept 4 ⟨⟨117760000000,122880000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17921_17978 : f4_17921_17978.accept 4 ⟨⟨112640000000,122880000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_17921_17951 done_p4_17956 (by decide +kernel)
theorem done_p4_17984 : p4_17984.accept 4 ⟨⟨112640000000,117760000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18008 : p4_18008.accept 4 ⟨⟨112640000000,115200000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18031 : p4_18031.accept 4 ⟨⟨115200000000,117760000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18008_18044 : f4_18008_18044.accept 4 ⟨⟨112640000000,117760000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_18008 done_p4_18031 (by decide +kernel)
theorem done_f4_17984_18044 : f4_17984_18044.accept 4 ⟨⟨112640000000,117760000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_17984 done_f4_18008_18044 (by decide +kernel)
theorem done_p4_18049 : p4_18049.accept 4 ⟨⟨117760000000,122880000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18065 : p4_18065.accept 4 ⟨⟨117760000000,122880000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18049_18079 : f4_18049_18079.accept 4 ⟨⟨117760000000,122880000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_18049 done_p4_18065 (by decide +kernel)
theorem done_f4_17984_18079 : f4_17984_18079.accept 4 ⟨⟨112640000000,122880000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_17984_18044 done_f4_18049_18079 (by decide +kernel)
theorem done_f4_17921_18079 : f4_17921_18079.accept 4 ⟨⟨112640000000,122880000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_17921_17978 done_f4_17984_18079 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
