import Candidate.Sheet4_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_11202 : p4_11202.accept 4 ⟨⟨61440000000,66560000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11213 : p4_11213.accept 4 ⟨⟨66560000000,69120000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11220 : p4_11220.accept 4 ⟨⟨69120000000,71680000000⟩,⟨266240000000,268800000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11239 : p4_11239.accept 4 ⟨⟨69120000000,71680000000⟩,⟨268800000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11220_11256 : f4_11220_11256.accept 4 ⟨⟨69120000000,71680000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_11220 done_p4_11239 (by decide +kernel)
theorem done_f4_11213_11256 : f4_11213_11256.accept 4 ⟨⟨66560000000,71680000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_11213 done_f4_11220_11256 (by decide +kernel)
theorem done_p4_11260 : p4_11260.accept 4 ⟨⟨66560000000,69120000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11265 : p4_11265.accept 4 ⟨⟨69120000000,71680000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11260_11289 : f4_11260_11289.accept 4 ⟨⟨66560000000,71680000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_11260 done_p4_11265 (by decide +kernel)
theorem done_f4_11213_11289 : f4_11213_11289.accept 4 ⟨⟨66560000000,71680000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_11213_11256 done_f4_11260_11289 (by decide +kernel)
theorem done_f4_11202_11289 : f4_11202_11289.accept 4 ⟨⟨61440000000,71680000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_11202 done_f4_11213_11289 (by decide +kernel)
theorem done_p4_11293 : p4_11293.accept 4 ⟨⟨61440000000,71680000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11202_11314 : f4_11202_11314.accept 4 ⟨⟨61440000000,71680000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_11202_11289 done_p4_11293 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
