import Candidate.Sheet4_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_11904 : p4_11904.accept 4 ⟨⟨61440000000,71680000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11924 : p4_11924.accept 4 ⟨⟨61440000000,71680000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11904_11939 : f4_11904_11939.accept 4 ⟨⟨61440000000,71680000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_11904 done_p4_11924 (by decide +kernel)
theorem done_p4_11944 : p4_11944.accept 4 ⟨⟨71680000000,76800000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11953 : p4_11953.accept 4 ⟨⟨76800000000,81920000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11944_11973 : f4_11944_11973.accept 4 ⟨⟨71680000000,81920000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_11944 done_p4_11953 (by decide +kernel)
theorem done_p4_11977 : p4_11977.accept 4 ⟨⟨71680000000,81920000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11944_11990 : f4_11944_11990.accept 4 ⟨⟨71680000000,81920000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_11944_11973 done_p4_11977 (by decide +kernel)
theorem done_f4_11904_11990 : f4_11904_11990.accept 4 ⟨⟨61440000000,81920000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_11904_11939 done_f4_11944_11990 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
