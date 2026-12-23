import Candidate.Sheet3_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_15830 : p3_15830.accept 3 ⟨⟨102400000000,104960000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15842 : p3_15842.accept 3 ⟨⟨104960000000,107520000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15830_15862 : f3_15830_15862.accept 3 ⟨⟨102400000000,107520000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_15830 done_p3_15842 (by decide +kernel)
theorem done_p3_15867 : p3_15867.accept 3 ⟨⟨102400000000,104960000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15881 : p3_15881.accept 3 ⟨⟨102400000000,104960000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15867_15892 : f3_15867_15892.accept 3 ⟨⟨102400000000,104960000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_15867 done_p3_15881 (by decide +kernel)
theorem done_p3_15897 : p3_15897.accept 3 ⟨⟨104960000000,107520000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15912 : p3_15912.accept 3 ⟨⟨104960000000,107520000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15897_15923 : f3_15897_15923.accept 3 ⟨⟨104960000000,107520000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_15897 done_p3_15912 (by decide +kernel)
theorem done_f3_15867_15923 : f3_15867_15923.accept 3 ⟨⟨102400000000,107520000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_15867_15892 done_f3_15897_15923 (by decide +kernel)
theorem done_f3_15830_15923 : f3_15830_15923.accept 3 ⟨⟨102400000000,107520000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_15830_15862 done_f3_15867_15923 (by decide +kernel)
theorem done_p3_15928 : p3_15928.accept 3 ⟨⟨107520000000,112640000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15830_15942 : f3_15830_15942.accept 3 ⟨⟨102400000000,112640000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_15830_15923 done_p3_15928 (by decide +kernel)
theorem done_p3_15951 : p3_15951.accept 3 ⟨⟨102400000000,104960000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15971 : p3_15971.accept 3 ⟨⟨104960000000,107520000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15951_15975 : f3_15951_15975.accept 3 ⟨⟨102400000000,107520000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_15951 done_p3_15971 (by decide +kernel)
theorem done_p3_15979 : p3_15979.accept 3 ⟨⟨102400000000,107520000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15951_15984 : f3_15951_15984.accept 3 ⟨⟨102400000000,107520000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_15951_15975 done_p3_15979 (by decide +kernel)
theorem done_p3_15987 : p3_15987.accept 3 ⟨⟨107520000000,112640000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15951_15991 : f3_15951_15991.accept 3 ⟨⟨102400000000,112640000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_15951_15984 done_p3_15987 (by decide +kernel)
theorem done_f3_15830_15991 : f3_15830_15991.accept 3 ⟨⟨102400000000,112640000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_15830_15942 done_f3_15951_15991 (by decide +kernel)
theorem done_p3_15995 : p3_15995.accept 3 ⟨⟨112640000000,122880000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15830_16014 : f3_15830_16014.accept 3 ⟨⟨102400000000,122880000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_15830_15991 done_p3_15995 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
