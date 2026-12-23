import Candidate.Sheet2_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_1648 : p2_1648.accept 2 ⟨⟨61440000000,64000000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1671 : p2_1671.accept 2 ⟨⟨64000000000,66560000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1686 : p2_1686.accept 2 ⟨⟨64000000000,66560000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1671_1697 : f2_1671_1697.accept 2 ⟨⟨64000000000,66560000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_1671 done_p2_1686 (by decide +kernel)
theorem done_f2_1648_1697 : f2_1648_1697.accept 2 ⟨⟨61440000000,66560000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_1648 done_f2_1671_1697 (by decide +kernel)
theorem done_p2_1702 : p2_1702.accept 2 ⟨⟨61440000000,64000000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1715 : p2_1715.accept 2 ⟨⟨64000000000,66560000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1702_1728 : f2_1702_1728.accept 2 ⟨⟨61440000000,66560000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_1702 done_p2_1715 (by decide +kernel)
theorem done_f2_1648_1728 : f2_1648_1728.accept 2 ⟨⟨61440000000,66560000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_1648_1697 done_f2_1702_1728 (by decide +kernel)
theorem done_p2_1735 : p2_1735.accept 2 ⟨⟨66560000000,69120000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1750 : p2_1750.accept 2 ⟨⟨66560000000,69120000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1735_1759 : f2_1735_1759.accept 2 ⟨⟨66560000000,69120000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_1735 done_p2_1750 (by decide +kernel)
theorem done_p2_1764 : p2_1764.accept 2 ⟨⟨69120000000,71680000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1735_1776 : f2_1735_1776.accept 2 ⟨⟨66560000000,71680000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_1735_1759 done_p2_1764 (by decide +kernel)
theorem done_p2_1781 : p2_1781.accept 2 ⟨⟨66560000000,69120000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1796 : p2_1796.accept 2 ⟨⟨69120000000,71680000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1781_1807 : f2_1781_1807.accept 2 ⟨⟨66560000000,71680000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_1781 done_p2_1796 (by decide +kernel)
theorem done_f2_1735_1807 : f2_1735_1807.accept 2 ⟨⟨66560000000,71680000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_1735_1776 done_f2_1781_1807 (by decide +kernel)
theorem done_f2_1648_1807 : f2_1648_1807.accept 2 ⟨⟨61440000000,71680000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_1648_1728 done_f2_1735_1807 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
