import Candidate.Sheet1_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_6858 : p1_6858.accept 1 ⟨⟨40960000000,46080000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6881 : p1_6881.accept 1 ⟨⟨40960000000,43520000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6892 : p1_6892.accept 1 ⟨⟨43520000000,46080000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6881_6906 : f1_6881_6906.accept 1 ⟨⟨40960000000,46080000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_6881 done_p1_6892 (by decide +kernel)
theorem done_f1_6858_6906 : f1_6858_6906.accept 1 ⟨⟨40960000000,46080000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_6858 done_f1_6881_6906 (by decide +kernel)
theorem done_p1_6911 : p1_6911.accept 1 ⟨⟨46080000000,48640000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6921 : p1_6921.accept 1 ⟨⟨48640000000,51200000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6911_6936 : f1_6911_6936.accept 1 ⟨⟨46080000000,51200000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_6911 done_p1_6921 (by decide +kernel)
theorem done_p1_6942 : p1_6942.accept 1 ⟨⟨46080000000,51200000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6911_6959 : f1_6911_6959.accept 1 ⟨⟨46080000000,51200000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_6911_6936 done_p1_6942 (by decide +kernel)
theorem done_f1_6858_6959 : f1_6858_6959.accept 1 ⟨⟨40960000000,51200000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_6858_6906 done_f1_6911_6959 (by decide +kernel)
theorem done_p1_6965 : p1_6965.accept 1 ⟨⟨40960000000,46080000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6980 : p1_6980.accept 1 ⟨⟨40960000000,46080000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6965_6991 : f1_6965_6991.accept 1 ⟨⟨40960000000,46080000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_6965 done_p1_6980 (by decide +kernel)
theorem done_p1_6997 : p1_6997.accept 1 ⟨⟨46080000000,51200000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7019 : p1_7019.accept 1 ⟨⟨46080000000,51200000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6997_7038 : f1_6997_7038.accept 1 ⟨⟨46080000000,51200000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_6997 done_p1_7019 (by decide +kernel)
theorem done_f1_6965_7038 : f1_6965_7038.accept 1 ⟨⟨40960000000,51200000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_6965_6991 done_f1_6997_7038 (by decide +kernel)
theorem done_f1_6858_7038 : f1_6858_7038.accept 1 ⟨⟨40960000000,51200000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_6858_6959 done_f1_6965_7038 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
