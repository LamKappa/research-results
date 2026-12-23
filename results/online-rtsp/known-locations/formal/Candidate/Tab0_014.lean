import Candidate.Sheet0_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_1764 : p0_1764.accept 0 ⟨⟨10240000000,15360000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1786 : p0_1786.accept 0 ⟨⟨15360000000,20480000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1764_1793 : f0_1764_1793.accept 0 ⟨⟨10240000000,20480000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_1764 done_p0_1786 (by decide +kernel)
theorem done_p0_1799 : p0_1799.accept 0 ⟨⟨10240000000,15360000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1821 : p0_1821.accept 0 ⟨⟨15360000000,20480000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1799_1836 : f0_1799_1836.accept 0 ⟨⟨10240000000,20480000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_1799 done_p0_1821 (by decide +kernel)
theorem done_f0_1764_1836 : f0_1764_1836.accept 0 ⟨⟨10240000000,20480000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_1764_1793 done_f0_1799_1836 (by decide +kernel)
theorem done_p0_1843 : p0_1843.accept 0 ⟨⟨10240000000,15360000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1858 : p0_1858.accept 0 ⟨⟨15360000000,20480000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1843_1876 : f0_1843_1876.accept 0 ⟨⟨10240000000,20480000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_1843 done_p0_1858 (by decide +kernel)
theorem done_p0_1880 : p0_1880.accept 0 ⟨⟨10240000000,20480000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1843_1895 : f0_1843_1895.accept 0 ⟨⟨10240000000,20480000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_1843_1876 done_p0_1880 (by decide +kernel)
theorem done_f0_1764_1895 : f0_1764_1895.accept 0 ⟨⟨10240000000,20480000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_1764_1836 done_f0_1843_1895 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
