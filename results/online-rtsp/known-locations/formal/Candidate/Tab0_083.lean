import Candidate.Sheet0_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_8935 : p0_8935.accept 0 ⟨⟨163200000000,163360000000⟩,⟨640000000,800000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8938 : p0_8938.accept 0 ⟨⟨163360000000,163520000000⟩,⟨640000000,720000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8959 : p0_8959.accept 0 ⟨⟨163360000000,163440000000⟩,⟨720000000,800000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8964 : p0_8964.accept 0 ⟨⟨163440000000,163520000000⟩,⟨720000000,760000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8983 : p0_8983.accept 0 ⟨⟨163440000000,163520000000⟩,⟨760000000,800000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8964_8992 : f0_8964_8992.accept 0 ⟨⟨163440000000,163520000000⟩,⟨720000000,800000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_8964 done_p0_8983 (by decide +kernel)
theorem done_f0_8959_8992 : f0_8959_8992.accept 0 ⟨⟨163360000000,163520000000⟩,⟨720000000,800000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8959 done_f0_8964_8992 (by decide +kernel)
theorem done_f0_8938_8992 : f0_8938_8992.accept 0 ⟨⟨163360000000,163520000000⟩,⟨640000000,800000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_8938 done_f0_8959_8992 (by decide +kernel)
theorem done_f0_8935_8992 : f0_8935_8992.accept 0 ⟨⟨163200000000,163520000000⟩,⟨640000000,800000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8935 done_f0_8938_8992 (by decide +kernel)
theorem done_p0_8994 : p0_8994.accept 0 ⟨⟨163200000000,163360000000⟩,⟨800000000,960000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8999 : p0_8999.accept 0 ⟨⟨163360000000,163520000000⟩,⟨800000000,880000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9025 : p0_9025.accept 0 ⟨⟨163360000000,163520000000⟩,⟨880000000,960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8999_9045 : f0_8999_9045.accept 0 ⟨⟨163360000000,163520000000⟩,⟨800000000,960000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_8999 done_p0_9025 (by decide +kernel)
theorem done_f0_8994_9045 : f0_8994_9045.accept 0 ⟨⟨163200000000,163520000000⟩,⟨800000000,960000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8994 done_f0_8999_9045 (by decide +kernel)
theorem done_f0_8935_9045 : f0_8935_9045.accept 0 ⟨⟨163200000000,163520000000⟩,⟨640000000,960000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_8935_8992 done_f0_8994_9045 (by decide +kernel)
theorem done_p0_9046 : p0_9046.accept 0 ⟨⟨163520000000,163840000000⟩,⟨640000000,960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8935_9046 : f0_8935_9046.accept 0 ⟨⟨163200000000,163840000000⟩,⟨640000000,960000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_8935_9045 done_p0_9046 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
