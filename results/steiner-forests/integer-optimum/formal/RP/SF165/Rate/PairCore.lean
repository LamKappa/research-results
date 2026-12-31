import RP.SF165.Rate.PairPrice

namespace R65.Rate
open Cfg

/-- The four integers parameterizing a two-owner occurrence stand for the two-seat
count, its retained count, the retained broad owner count and the derived free count. -/
def Pair.Valid (p : Pair) :=
  p.both ≤ 2 ∧ p.kept ≤ p.both ∧ p.broad ≤ 1 ∧ p.both+p.broad ≤ 2

instance (p : Pair) : Decidable p.Valid := by unfold Pair.Valid; infer_instance

theorem pair_mem (p : Pair) : p ∈ pairs ↔ p.Valid := by
  constructor
  · exact (show ∀ q ∈ pairs, q.Valid by decide +kernel) p
  have h : ∀ i j e : Fin 3, (Pair.mk i j e).Valid → Pair.mk i j e ∈ pairs := by
    decide +kernel
  rcases p with ⟨m,j,e⟩
  intro hp
  simp only [Pair.Valid] at hp
  obtain ⟨hm,hj,he,hb⟩ := hp
  exact h ⟨m,by omega⟩ ⟨j,by omega⟩ ⟨e,by omega⟩ ⟨hm,hj,he,hb⟩

theorem Pair.Valid.assigned {p : Pair} (h : p.Valid) :
    p.kept + p.broad + p.free = 2 ∧
    ∀ pr : Bool, p.forced pr = false → 1 ≤ p.free := by
  rcases p with ⟨m,j,e⟩
  simp only [Pair.Valid,Pair.free,Pair.forced] at h ⊢
  constructor
  · omega
  intro pr he
  have heq : e ≠ 1 := by intro ha; simp [ha] at he
  have hmq : m ≠ 2 := by intro ha; simp [ha] at he
  omega

theorem Pair.mono {p : Pair} {s f R₁ R₂ S₁ S₂ : ℚ} {pr wide send : Bool}
    (hr : R₁ ≤ R₂) (hs : S₁ ≤ S₂) :
    p.cost pr wide send s f R₁ S₁ ≤ p.cost pr wide send s f R₂ S₂ := by
  let z : W3 := ⟨1,0,0⟩
  have hz : z.Good := by norm_num [z,W3.Good]
  have hu := hr.trans_eq (z.avg_const hz R₂).symm
  have hv := hs.trans_eq (z.avg_const hz S₂).symm
  have he := p.cost_avg hz pr wide send (fun _ => s) (fun _ => f) hu hv
  simpa only [W3.avg_const hz] using he

def paired (s f : ℚ) (wide : Bool) (z : Body) :=
  if wide then w+C-s*z.v-r*f*z.vt
  else w+r*(z.v-z.vt)/3+r*z.vt-r*f*z.vt-s*z.v

theorem paired_eq (s f : ℚ) (wide : Bool) (z : Body) :
    paired s f wide z = if wide then w+C-s*z.v-r*f*z.vt
      else w-s*z.v+r*((z.v-z.vt)/3+z.vt*(1-f)) := by
  cases wide
  · simp only [paired,Bool.false_eq_true,ite_false]
    ring
  rfl

end R65.Rate
