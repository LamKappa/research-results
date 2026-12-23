import Candidate.Sheet1_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_7129 : p1_7129.accept 1 ⟨⟨56320000000,58880000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7146 : p1_7146.accept 1 ⟨⟨58880000000,61440000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7129_7165 : f1_7129_7165.accept 1 ⟨⟨56320000000,61440000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_7129 done_p1_7146 (by decide +kernel)
theorem done_p1_7171 : p1_7171.accept 1 ⟨⟨56320000000,58880000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7186 : p1_7186.accept 1 ⟨⟨56320000000,58880000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7171_7197 : f1_7171_7197.accept 1 ⟨⟨56320000000,58880000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_7171 done_p1_7186 (by decide +kernel)
theorem done_p1_7202 : p1_7202.accept 1 ⟨⟨58880000000,61440000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7217 : p1_7217.accept 1 ⟨⟨58880000000,61440000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7202_7234 : f1_7202_7234.accept 1 ⟨⟨58880000000,61440000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_7202 done_p1_7217 (by decide +kernel)
theorem done_f1_7171_7234 : f1_7171_7234.accept 1 ⟨⟨56320000000,61440000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_7171_7197 done_f1_7202_7234 (by decide +kernel)
theorem done_f1_7129_7234 : f1_7129_7234.accept 1 ⟨⟨56320000000,61440000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_7129_7165 done_f1_7171_7234 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
