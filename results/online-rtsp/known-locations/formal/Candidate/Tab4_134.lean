import Candidate.Sheet4_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_17178 : p4_17178.accept 4 ⟨⟨97280000000,99840000000⟩,⟨184320000000,186880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17195 : p4_17195.accept 4 ⟨⟨97280000000,99840000000⟩,⟨186880000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17178_17206 : f4_17178_17206.accept 4 ⟨⟨97280000000,99840000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_17178 done_p4_17195 (by decide +kernel)
theorem done_p4_17211 : p4_17211.accept 4 ⟨⟨99840000000,102400000000⟩,⟨184320000000,186880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17228 : p4_17228.accept 4 ⟨⟨99840000000,102400000000⟩,⟨186880000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17211_17241 : f4_17211_17241.accept 4 ⟨⟨99840000000,102400000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_17211 done_p4_17228 (by decide +kernel)
theorem done_f4_17178_17241 : f4_17178_17241.accept 4 ⟨⟨97280000000,102400000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_17178_17206 done_f4_17211_17241 (by decide +kernel)
theorem done_p4_17247 : p4_17247.accept 4 ⟨⟨97280000000,99840000000⟩,⟨189440000000,192000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17262 : p4_17262.accept 4 ⟨⟨97280000000,99840000000⟩,⟨192000000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17247_17273 : f4_17247_17273.accept 4 ⟨⟨97280000000,99840000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_17247 done_p4_17262 (by decide +kernel)
theorem done_p4_17278 : p4_17278.accept 4 ⟨⟨99840000000,102400000000⟩,⟨189440000000,192000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17293 : p4_17293.accept 4 ⟨⟨99840000000,102400000000⟩,⟨192000000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17278_17304 : f4_17278_17304.accept 4 ⟨⟨99840000000,102400000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_17278 done_p4_17293 (by decide +kernel)
theorem done_f4_17247_17304 : f4_17247_17304.accept 4 ⟨⟨97280000000,102400000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_17247_17273 done_f4_17278_17304 (by decide +kernel)
theorem done_f4_17178_17304 : f4_17178_17304.accept 4 ⟨⟨97280000000,102400000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_17178_17241 done_f4_17247_17304 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
