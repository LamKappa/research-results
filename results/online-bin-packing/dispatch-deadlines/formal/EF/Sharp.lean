import EF.Lower
import EF.Upper

namespace OBP.EF

theorem sharp : Sharp := by
  refine ⟨⟨algorithm,isEF⟩,?_⟩
  intro A h
  constructor
  · intro xs hv
    linarith only [upper A h xs hv, (opt_pack hv).volume]
  intro r C m hr
  have hp : 0 < 7 - 3*r := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max 2 (m:ℝ)) ((r+C-1)/(7-3*r)))
  obtain ⟨hm,hq⟩ := max_lt_iff.mp hn
  obtain ⟨h2,h3⟩ := max_lt_iff.mp hm
  have nm : m < n := by exact_mod_cast h3
  obtain ⟨xs,hv,ho,hc⟩ := lower n (by exact_mod_cast h2.le)
  refine ⟨xs,hv,by omega,?_⟩
  rw [ho,hc A h]
  push_cast
  linarith [(div_lt_iff₀ hp).mp hq]

end OBP.EF
