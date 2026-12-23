import Candidate.Sheet3_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_5381 : p3_5381.accept 3 ⟨⟨30720000000,35840000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5396 : p3_5396.accept 3 ⟨⟨30720000000,35840000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5381_5407 : f3_5381_5407.accept 3 ⟨⟨30720000000,35840000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5381 done_p3_5396 (by decide +kernel)
theorem done_p3_5412 : p3_5412.accept 3 ⟨⟨35840000000,40960000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5427 : p3_5427.accept 3 ⟨⟨35840000000,40960000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5412_5438 : f3_5412_5438.accept 3 ⟨⟨35840000000,40960000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5412 done_p3_5427 (by decide +kernel)
theorem done_f3_5381_5438 : f3_5381_5438.accept 3 ⟨⟨30720000000,40960000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_5381_5407 done_f3_5412_5438 (by decide +kernel)
theorem done_p3_5444 : p3_5444.accept 3 ⟨⟨30720000000,35840000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5469 : p3_5469.accept 3 ⟨⟨35840000000,40960000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5484 : p3_5484.accept 3 ⟨⟨35840000000,40960000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5469_5495 : f3_5469_5495.accept 3 ⟨⟨35840000000,40960000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5469 done_p3_5484 (by decide +kernel)
theorem done_f3_5444_5495 : f3_5444_5495.accept 3 ⟨⟨30720000000,40960000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_5444 done_f3_5469_5495 (by decide +kernel)
theorem done_f3_5381_5495 : f3_5381_5495.accept 3 ⟨⟨30720000000,40960000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_5381_5438 done_f3_5444_5495 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
