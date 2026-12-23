import Candidate.Sheet0_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_8847 : p0_8847.accept 0 ⟨⟨163520000000,163600000000⟩,⟨480000000,520000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8860 : p0_8860.accept 0 ⟨⟨163520000000,163600000000⟩,⟨520000000,560000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8847_8875 : f0_8847_8875.accept 0 ⟨⟨163520000000,163600000000⟩,⟨480000000,560000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_8847 done_p0_8860 (by decide +kernel)
theorem done_p0_8878 : p0_8878.accept 0 ⟨⟨163600000000,163680000000⟩,⟨480000000,560000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8847_8882 : f0_8847_8882.accept 0 ⟨⟨163520000000,163680000000⟩,⟨480000000,560000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_8847_8875 done_p0_8878 (by decide +kernel)
theorem done_p0_8888 : p0_8888.accept 0 ⟨⟨163520000000,163560000000⟩,⟨560000000,600000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8896 : p0_8896.accept 0 ⟨⟨163560000000,163600000000⟩,⟨560000000,600000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8888_8915 : f0_8888_8915.accept 0 ⟨⟨163520000000,163600000000⟩,⟨560000000,600000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8888 done_p0_8896 (by decide +kernel)
theorem done_p0_8919 : p0_8919.accept 0 ⟨⟨163520000000,163600000000⟩,⟨600000000,640000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8888_8926 : f0_8888_8926.accept 0 ⟨⟨163520000000,163600000000⟩,⟨560000000,640000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_8888_8915 done_p0_8919 (by decide +kernel)
theorem done_p0_8927 : p0_8927.accept 0 ⟨⟨163600000000,163680000000⟩,⟨560000000,640000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8888_8927 : f0_8888_8927.accept 0 ⟨⟨163520000000,163680000000⟩,⟨560000000,640000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_8888_8926 done_p0_8927 (by decide +kernel)
theorem done_f0_8847_8927 : f0_8847_8927.accept 0 ⟨⟨163520000000,163680000000⟩,⟨480000000,640000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_8847_8882 done_f0_8888_8927 (by decide +kernel)
theorem done_p0_8928 : p0_8928.accept 0 ⟨⟨163680000000,163840000000⟩,⟨480000000,640000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8847_8928 : f0_8847_8928.accept 0 ⟨⟨163520000000,163840000000⟩,⟨480000000,640000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_8847_8927 done_p0_8928 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
