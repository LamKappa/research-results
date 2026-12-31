import RP.SF165.Rate.Graph.Streams
import RP.SF165.Rate.Graph.Kinds

namespace R65.Rate.Graph.Zone
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h e i : E}
  {Z : Zone G h} {r : Bool} {S : Finset V} {f g : Bool → E} {u w : E → ℤ}

def Full (u : E → ℤ) (e : E) := u e = 1 ∨ u e = -1

omit [DecidableEq E] in
theorem signs (G : Ends V E) (u : E → ℤ) (he : e ∈ G.cut S) :
    G.outward u S e = if G.a e ∈ S then u e else -u e := by
  have hc := G.mem_cut.mp he
  unfold Ends.outward
  by_cases a : G.a e ∈ S
  · have b : G.b e ∉ S := fun hb => hc (iff_of_true a hb)
    simp [a,b]
  have b : G.b e ∈ S := by tauto
  simp [a,b]

omit [DecidableEq E] in
theorem full_iff {S : Finset V} (he : e ∈ G.cut S) :
    Full u e ↔ G.outward u S e = 1 ∨ G.outward u S e = -1 := by
  rw [signs G u he,Full]
  split <;> omega

theorem Stream.positive (hu : Z.Stream f u) (he : e ∈ Z.along S)
    (hn : Z.load f false S - Z.load f true S = (Z.along S).card) :
    G.outward u S e = 1 := by
  apply G.saturate hu.bound _ he
  rw [hu.billed]
  exact hn

theorem Stream.negative (hu : Z.Stream f u) (he : e ∈ Z.along S)
    (hn : Z.load f false S - Z.load f true S = -((Z.along S).card:ℤ)) :
    G.outward u S e = -1 := by
  have h₁ (i) (hi : i ∈ Z.along S) := (G.outward_bounds hu.bound (mem_along.mp hi).1 S).1
  by_contra h
  have ht := sum_lt_sum h₁ ⟨e,he,(h₁ e he).lt_of_ne (Ne.symm h)⟩
  rw [hu.cut_value,hn,sum_const,nsmul_eq_mul,mul_neg,mul_one] at ht
  exact (lt_irrefl _ ht)

theorem Split.used (hs : Z.Split S) (c : Code G v) (hu : Z.Stream f u)
    (hc : (Z.along S).card = 3) (he : e ∈ Z.along S) :
    G.outward u S e = 1 := by
  apply hu.positive he
  rw [full_load c hu.assigned hs.left,empty_load hs.right,hc]; norm_num

theorem High.used (ha : Z.High e) (c : Code G v) (hu : Z.Stream f u) : Full u e := by
  obtain ⟨S,hS,hc,he⟩ := ha
  exact (full_iff (mem_along.mp he).2).mpr (.inl (hS.used c hu hc he))

theorem High.fixed (ha : Z.High e) (c : Code G v) (hu : Z.Stream f u) (hw : Z.Stream g w) :
    u e = w e := by
  obtain ⟨S,hS,hc,he⟩ := ha
  have ht := (hS.used c hu hc he).trans (hS.used c hw hc he).symm
  rw [signs G u (mem_along.mp he).2,signs G w (mem_along.mp he).2] at ht
  split at ht <;> omega

theorem Isolated.used (hs : Z.Isolated r i S) (hu : Z.Stream f u)
    (hf : f r=i) (hc : (Z.along S).card = 2) (he : e ∈ Z.along S) : Full u e := by
  have h₁ := hs.one.load_eq f
  rw [ite_eq_left hf.symm] at h₁
  have h₂ := empty_load hs.other f
  apply (full_iff (mem_along.mp he).2).mpr
  cases r
  · left; apply hu.positive he
    change Z.load f true S=0 at h₂
    rw [h₁,h₂,hc];norm_num
  right; apply hu.negative he
  change Z.load f false S=0 at h₂
  rw [h₁,h₂,hc];norm_num

theorem Isolated.limited (hs : Z.Isolated r i S) (hu : Z.Stream f u)
    (hf : f r ≠ i) {a b : E} (hab : a ≠ b) (he : Z.along S={a,b})
    (ha : Full u a) (hb : Full u b) : False := by
  have h₁ := hs.one.load_eq f
  rw [ite_eq_right (Ne.symm hf)] at h₁
  have h₂ := empty_load hs.other f
  have hA := (full_iff (G:=G) (S:=S)
    (mem_along.mp (show a ∈ Z.along S by rw [he]; simp)).2).mp ha
  have hB := (full_iff (G:=G) (S:=S)
    (mem_along.mp (show b ∈ Z.along S by rw [he]; simp)).2).mp hb
  have hh := hu.cut_value S
  rw [he,sum_pair hab] at hh
  cases r
  · change Z.load f true S=0 at h₂; omega
  change Z.load f false S=0 at h₂; omega

end
end R65.Rate.Graph.Zone
