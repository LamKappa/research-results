import Candidate.Sheet0_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_1609 : p0_1609.accept 0 ⟨⟨10240000000,15360000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1624 : p0_1624.accept 0 ⟨⟨10240000000,15360000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1609_1633 : f0_1609_1633.accept 0 ⟨⟨10240000000,15360000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1609 done_p0_1624 (by decide +kernel)
theorem done_p0_1637 : p0_1637.accept 0 ⟨⟨15360000000,20480000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1609_1644 : f0_1609_1644.accept 0 ⟨⟨10240000000,20480000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_1609_1633 done_p0_1637 (by decide +kernel)
theorem done_p0_1650 : p0_1650.accept 0 ⟨⟨10240000000,15360000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1676 : p0_1676.accept 0 ⟨⟨15360000000,20480000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1650_1683 : f0_1650_1683.accept 0 ⟨⟨10240000000,20480000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_1650 done_p0_1676 (by decide +kernel)
theorem done_f0_1609_1683 : f0_1609_1683.accept 0 ⟨⟨10240000000,20480000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_1609_1644 done_f0_1650_1683 (by decide +kernel)
theorem done_p0_1690 : p0_1690.accept 0 ⟨⟨10240000000,15360000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1714 : p0_1714.accept 0 ⟨⟨15360000000,20480000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1690_1721 : f0_1690_1721.accept 0 ⟨⟨10240000000,20480000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_1690 done_p0_1714 (by decide +kernel)
theorem done_p0_1727 : p0_1727.accept 0 ⟨⟨10240000000,15360000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1749 : p0_1749.accept 0 ⟨⟨15360000000,20480000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1727_1756 : f0_1727_1756.accept 0 ⟨⟨10240000000,20480000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_1727 done_p0_1749 (by decide +kernel)
theorem done_f0_1690_1756 : f0_1690_1756.accept 0 ⟨⟨10240000000,20480000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_1690_1721 done_f0_1727_1756 (by decide +kernel)
theorem done_f0_1609_1756 : f0_1609_1756.accept 0 ⟨⟨10240000000,20480000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_1609_1683 done_f0_1690_1756 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
