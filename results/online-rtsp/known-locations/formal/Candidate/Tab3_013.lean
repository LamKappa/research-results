import Candidate.Sheet3_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_1598 : p3_1598.accept 3 ⟨⟨10240000000,15360000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1613 : p3_1613.accept 3 ⟨⟨10240000000,15360000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1598_1624 : f3_1598_1624.accept 3 ⟨⟨10240000000,15360000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1598 done_p3_1613 (by decide +kernel)
theorem done_p3_1629 : p3_1629.accept 3 ⟨⟨15360000000,20480000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1644 : p3_1644.accept 3 ⟨⟨15360000000,20480000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1629_1655 : f3_1629_1655.accept 3 ⟨⟨15360000000,20480000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1629 done_p3_1644 (by decide +kernel)
theorem done_f3_1598_1655 : f3_1598_1655.accept 3 ⟨⟨10240000000,20480000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_1598_1624 done_f3_1629_1655 (by decide +kernel)
theorem done_p3_1661 : p3_1661.accept 3 ⟨⟨10240000000,15360000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1676 : p3_1676.accept 3 ⟨⟨10240000000,15360000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1661_1687 : f3_1661_1687.accept 3 ⟨⟨10240000000,15360000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1661 done_p3_1676 (by decide +kernel)
theorem done_p3_1692 : p3_1692.accept 3 ⟨⟨15360000000,20480000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1707 : p3_1707.accept 3 ⟨⟨15360000000,20480000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1692_1718 : f3_1692_1718.accept 3 ⟨⟨15360000000,20480000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1692 done_p3_1707 (by decide +kernel)
theorem done_f3_1661_1718 : f3_1661_1718.accept 3 ⟨⟨10240000000,20480000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_1661_1687 done_f3_1692_1718 (by decide +kernel)
theorem done_f3_1598_1718 : f3_1598_1718.accept 3 ⟨⟨10240000000,20480000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_1598_1655 done_f3_1661_1718 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
