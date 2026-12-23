import Candidate.Sheet3_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_10883 : p3_10883.accept 3 ⟨⟨76800000000,78080000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10890 : p3_10890.accept 3 ⟨⟨78080000000,79360000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10883_10914 : f3_10883_10914.accept 3 ⟨⟨76800000000,79360000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_10883 done_p3_10890 (by decide +kernel)
theorem done_p3_10918 : p3_10918.accept 3 ⟨⟨76800000000,79360000000⟩,⟨120320000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10883_10941 : f3_10883_10941.accept 3 ⟨⟨76800000000,79360000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_10883_10914 done_p3_10918 (by decide +kernel)
theorem done_p3_10951 : p3_10951.accept 3 ⟨⟨79360000000,80000000000⟩,⟨117760000000,118400000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10975 : p3_10975.accept 3 ⟨⟨79360000000,80000000000⟩,⟨118400000000,119040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10951_10982 : f3_10951_10982.accept 3 ⟨⟨79360000000,80000000000⟩,⟨117760000000,119040000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_10951 done_p3_10975 (by decide +kernel)
theorem done_p3_10984 : p3_10984.accept 3 ⟨⟨80000000000,80640000000⟩,⟨117760000000,119040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10951_10995 : f3_10951_10995.accept 3 ⟨⟨79360000000,80640000000⟩,⟨117760000000,119040000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_10951_10982 done_p3_10984 (by decide +kernel)
theorem done_p3_10997 : p3_10997.accept 3 ⟨⟨79360000000,80640000000⟩,⟨119040000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10951_10998 : f3_10951_10998.accept 3 ⟨⟨79360000000,80640000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_10951_10995 done_p3_10997 (by decide +kernel)
theorem done_p3_11002 : p3_11002.accept 3 ⟨⟨80640000000,81920000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10951_11015 : f3_10951_11015.accept 3 ⟨⟨79360000000,81920000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_10951_10998 done_p3_11002 (by decide +kernel)
theorem done_p3_11019 : p3_11019.accept 3 ⟨⟨79360000000,80640000000⟩,⟨120320000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11032 : p3_11032.accept 3 ⟨⟨80640000000,81920000000⟩,⟨120320000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11019_11044 : f3_11019_11044.accept 3 ⟨⟨79360000000,81920000000⟩,⟨120320000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_11019 done_p3_11032 (by decide +kernel)
theorem done_f3_10951_11044 : f3_10951_11044.accept 3 ⟨⟨79360000000,81920000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_10951_11015 done_f3_11019_11044 (by decide +kernel)
theorem done_f3_10883_11044 : f3_10883_11044.accept 3 ⟨⟨76800000000,81920000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_10883_10941 done_f3_10951_11044 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
