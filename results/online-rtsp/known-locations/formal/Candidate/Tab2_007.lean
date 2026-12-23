import Candidate.Sheet2_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_887 : p2_887.accept 2 ⟨⟨40960000000,51200000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_896 : p2_896.accept 2 ⟨⟨51200000000,61440000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_921 : p2_921.accept 2 ⟨⟨51200000000,56320000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_929 : p2_929.accept 2 ⟨⟨56320000000,61440000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_921_950 : f2_921_950.accept 2 ⟨⟨51200000000,61440000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_921 done_p2_929 (by decide +kernel)
theorem done_f2_896_950 : f2_896_950.accept 2 ⟨⟨51200000000,61440000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_896 done_f2_921_950 (by decide +kernel)
theorem done_f2_887_950 : f2_887_950.accept 2 ⟨⟨40960000000,61440000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_887 done_f2_896_950 (by decide +kernel)
theorem done_p2_955 : p2_955.accept 2 ⟨⟨40960000000,51200000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_969 : p2_969.accept 2 ⟨⟨51200000000,56320000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_978 : p2_978.accept 2 ⟨⟨56320000000,61440000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_993 : p2_993.accept 2 ⟨⟨56320000000,61440000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_978_1010 : f2_978_1010.accept 2 ⟨⟨56320000000,61440000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_978 done_p2_993 (by decide +kernel)
theorem done_f2_969_1010 : f2_969_1010.accept 2 ⟨⟨51200000000,61440000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_969 done_f2_978_1010 (by decide +kernel)
theorem done_p2_1014 : p2_1014.accept 2 ⟨⟨51200000000,56320000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1023 : p2_1023.accept 2 ⟨⟨56320000000,61440000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1046 : p2_1046.accept 2 ⟨⟨56320000000,61440000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1023_1069 : f2_1023_1069.accept 2 ⟨⟨56320000000,61440000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_1023 done_p2_1046 (by decide +kernel)
theorem done_f2_1014_1069 : f2_1014_1069.accept 2 ⟨⟨51200000000,61440000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_1014 done_f2_1023_1069 (by decide +kernel)
theorem done_f2_969_1069 : f2_969_1069.accept 2 ⟨⟨51200000000,61440000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_969_1010 done_f2_1014_1069 (by decide +kernel)
theorem done_f2_955_1069 : f2_955_1069.accept 2 ⟨⟨40960000000,61440000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_955 done_f2_969_1069 (by decide +kernel)
theorem done_f2_887_1069 : f2_887_1069.accept 2 ⟨⟨40960000000,61440000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_887_950 done_f2_955_1069 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
