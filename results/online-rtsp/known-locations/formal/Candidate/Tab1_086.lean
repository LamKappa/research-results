import Candidate.Sheet1_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_10458 : p1_10458.accept 1 ⟨⟨40960000000,51200000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10477 : p1_10477.accept 1 ⟨⟨40960000000,51200000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10458_10486 : f1_10458_10486.accept 1 ⟨⟨40960000000,51200000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_10458 done_p1_10477 (by decide +kernel)
theorem done_p1_10491 : p1_10491.accept 1 ⟨⟨51200000000,61440000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10458_10509 : f1_10458_10509.accept 1 ⟨⟨40960000000,61440000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_10458_10486 done_p1_10491 (by decide +kernel)
theorem done_p1_10515 : p1_10515.accept 1 ⟨⟨40960000000,51200000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10528 : p1_10528.accept 1 ⟨⟨40960000000,51200000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10515_10539 : f1_10515_10539.accept 1 ⟨⟨40960000000,51200000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_10515 done_p1_10528 (by decide +kernel)
theorem done_p1_10542 : p1_10542.accept 1 ⟨⟨51200000000,61440000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10515_10550 : f1_10515_10550.accept 1 ⟨⟨40960000000,61440000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_10515_10539 done_p1_10542 (by decide +kernel)
theorem done_f1_10458_10550 : f1_10458_10550.accept 1 ⟨⟨40960000000,61440000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_10458_10509 done_f1_10515_10550 (by decide +kernel)
theorem done_p1_10556 : p1_10556.accept 1 ⟨⟨61440000000,71680000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10577 : p1_10577.accept 1 ⟨⟨71680000000,81920000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10556_10586 : f1_10556_10586.accept 1 ⟨⟨61440000000,81920000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_10556 done_p1_10577 (by decide +kernel)
theorem done_p1_10590 : p1_10590.accept 1 ⟨⟨61440000000,81920000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10556_10613 : f1_10556_10613.accept 1 ⟨⟨61440000000,81920000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_10556_10586 done_p1_10590 (by decide +kernel)
theorem done_f1_10458_10613 : f1_10458_10613.accept 1 ⟨⟨40960000000,81920000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_10458_10550 done_f1_10556_10613 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
