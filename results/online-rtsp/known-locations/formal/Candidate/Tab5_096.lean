import Candidate.Sheet5_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_12049 : p5_12049.accept 5 ⟨⟨51200000000,53760000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12069 : p5_12069.accept 5 ⟨⟨53760000000,56320000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12049_12080 : f5_12049_12080.accept 5 ⟨⟨51200000000,56320000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_12049 done_p5_12069 (by decide +kernel)
theorem done_p5_12085 : p5_12085.accept 5 ⟨⟨51200000000,53760000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12100 : p5_12100.accept 5 ⟨⟨53760000000,56320000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12085_12111 : f5_12085_12111.accept 5 ⟨⟨51200000000,56320000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_12085 done_p5_12100 (by decide +kernel)
theorem done_f5_12049_12111 : f5_12049_12111.accept 5 ⟨⟨51200000000,56320000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_12049_12080 done_f5_12085_12111 (by decide +kernel)
theorem done_p5_12117 : p5_12117.accept 5 ⟨⟨56320000000,58880000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12132 : p5_12132.accept 5 ⟨⟨58880000000,61440000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12117_12149 : f5_12117_12149.accept 5 ⟨⟨56320000000,61440000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_12117 done_p5_12132 (by decide +kernel)
theorem done_p5_12154 : p5_12154.accept 5 ⟨⟨56320000000,58880000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12170 : p5_12170.accept 5 ⟨⟨58880000000,61440000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12185 : p5_12185.accept 5 ⟨⟨58880000000,61440000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12170_12196 : f5_12170_12196.accept 5 ⟨⟨58880000000,61440000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12170 done_p5_12185 (by decide +kernel)
theorem done_f5_12154_12196 : f5_12154_12196.accept 5 ⟨⟨56320000000,61440000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_12154 done_f5_12170_12196 (by decide +kernel)
theorem done_f5_12117_12196 : f5_12117_12196.accept 5 ⟨⟨56320000000,61440000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_12117_12149 done_f5_12154_12196 (by decide +kernel)
theorem done_f5_12049_12196 : f5_12049_12196.accept 5 ⟨⟨51200000000,61440000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_12049_12111 done_f5_12117_12196 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
