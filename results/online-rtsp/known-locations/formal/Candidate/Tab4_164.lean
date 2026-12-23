import Candidate.Sheet4_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_21358 : p4_21358.accept 4 ⟨⟨122880000000,128000000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21379 : p4_21379.accept 4 ⟨⟨122880000000,125440000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21401 : p4_21401.accept 4 ⟨⟨125440000000,128000000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21379_21412 : f4_21379_21412.accept 4 ⟨⟨122880000000,128000000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_21379 done_p4_21401 (by decide +kernel)
theorem done_f4_21358_21412 : f4_21358_21412.accept 4 ⟨⟨122880000000,128000000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_21358 done_f4_21379_21412 (by decide +kernel)
theorem done_p4_21419 : p4_21419.accept 4 ⟨⟨128000000000,130560000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21443 : p4_21443.accept 4 ⟨⟨130560000000,133120000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21419_21460 : f4_21419_21460.accept 4 ⟨⟨128000000000,133120000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_21419 done_p4_21443 (by decide +kernel)
theorem done_p4_21465 : p4_21465.accept 4 ⟨⟨128000000000,130560000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21477 : p4_21477.accept 4 ⟨⟨130560000000,133120000000⟩,⟨199680000000,202240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21492 : p4_21492.accept 4 ⟨⟨130560000000,133120000000⟩,⟨202240000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21477_21501 : f4_21477_21501.accept 4 ⟨⟨130560000000,133120000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_21477 done_p4_21492 (by decide +kernel)
theorem done_f4_21465_21501 : f4_21465_21501.accept 4 ⟨⟨128000000000,133120000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_21465 done_f4_21477_21501 (by decide +kernel)
theorem done_f4_21419_21501 : f4_21419_21501.accept 4 ⟨⟨128000000000,133120000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_21419_21460 done_f4_21465_21501 (by decide +kernel)
theorem done_f4_21358_21501 : f4_21358_21501.accept 4 ⟨⟨122880000000,133120000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_21358_21412 done_f4_21419_21501 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
