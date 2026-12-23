import Candidate.Sheet4_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_23884 : p4_23884.accept 4 ⟨⟨112640000000,115200000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23903 : p4_23903.accept 4 ⟨⟨115200000000,117760000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23884_23907 : f4_23884_23907.accept 4 ⟨⟨112640000000,117760000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_23884 done_p4_23903 (by decide +kernel)
theorem done_p4_23911 : p4_23911.accept 4 ⟨⟨112640000000,115200000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23925 : p4_23925.accept 4 ⟨⟨115200000000,117760000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23911_23936 : f4_23911_23936.accept 4 ⟨⟨112640000000,117760000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_23911 done_p4_23925 (by decide +kernel)
theorem done_f4_23884_23936 : f4_23884_23936.accept 4 ⟨⟨112640000000,117760000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_23884_23907 done_f4_23911_23936 (by decide +kernel)
theorem done_p4_23941 : p4_23941.accept 4 ⟨⟨117760000000,122880000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23956 : p4_23956.accept 4 ⟨⟨117760000000,122880000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23941_23967 : f4_23941_23967.accept 4 ⟨⟨117760000000,122880000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_23941 done_p4_23956 (by decide +kernel)
theorem done_f4_23884_23967 : f4_23884_23967.accept 4 ⟨⟨112640000000,122880000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_23884_23936 done_f4_23941_23967 (by decide +kernel)
theorem done_p4_23973 : p4_23973.accept 4 ⟨⟨112640000000,115200000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23990 : p4_23990.accept 4 ⟨⟨115200000000,117760000000⟩,⟨256000000000,258560000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24003 : p4_24003.accept 4 ⟨⟨115200000000,117760000000⟩,⟨258560000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23990_24014 : f4_23990_24014.accept 4 ⟨⟨115200000000,117760000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_23990 done_p4_24003 (by decide +kernel)
theorem done_f4_23973_24014 : f4_23973_24014.accept 4 ⟨⟨112640000000,117760000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_23973 done_f4_23990_24014 (by decide +kernel)
theorem done_p4_24018 : p4_24018.accept 4 ⟨⟨112640000000,117760000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23973_24027 : f4_23973_24027.accept 4 ⟨⟨112640000000,117760000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_23973_24014 done_p4_24018 (by decide +kernel)
theorem done_p4_24032 : p4_24032.accept 4 ⟨⟨117760000000,122880000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24045 : p4_24045.accept 4 ⟨⟨117760000000,122880000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24032_24058 : f4_24032_24058.accept 4 ⟨⟨117760000000,122880000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_24032 done_p4_24045 (by decide +kernel)
theorem done_f4_23973_24058 : f4_23973_24058.accept 4 ⟨⟨112640000000,122880000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_23973_24027 done_f4_24032_24058 (by decide +kernel)
theorem done_f4_23884_24058 : f4_23884_24058.accept 4 ⟨⟨112640000000,122880000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_23884_23967 done_f4_23973_24058 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
