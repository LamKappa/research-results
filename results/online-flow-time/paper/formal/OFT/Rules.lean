module

public import OFT.Pair

/-! Table 1. The first stop is taken over the union of eligible
integer epochs. Rule I has priority at the two exceptional epochs. -/
@[expose] public section

noncomputable section
namespace OFT.Pair
open Finset

def Xsize (big : Bool) : ℝ := if big then 235 else 95
def Ysize (big : Bool) : ℝ := if big then 180 else 100

structure Test where
  t : ℝ
  z : ℝ
  c : ℝ
  big : Bool
  nt : NatTime t
  nz : NatTime z
  nc : NatTime c
  zp : 0 < z
  zu : z ≤ 103
  old : if big then 100 ≤ t ∧ 180 ≤ t+c else 95 ≤ t
  endpt : t+2*z+c ≤ 386
  full : 0 < Xsize big+100-t ∧ Xsize big+100-t < 2*z

namespace Test

def W (p : Test) := Xsize p.big+100-p.t
def r (v : ℝ) := 100-v
def x (p : Test) (v : ℝ) := Xsize p.big - (p.t-v)

structure Margin (p : Test) (v : ℝ) : Prop where
  r_c : 1 ≤ r v-p.c
  x_z : 1 ≤ p.x v-p.z
  long_y : 1 ≤ r v+80-p.z-p.c
  both_z : 1 ≤ 2*p.z-p.x v-r v

variable {p : Test} {v : ℝ}

theorem Margin.before (h : p.Margin v) : v < 100 := by
  have he := h.r_c;unfold r at he;linarith [p.nc.nn]

theorem Margin.zr (h : p.Margin v) : r v + 2 ≤ p.z := by
  linarith [h.x_z,h.both_z]

theorem Margin.zw (h : p.Margin v) : p.z < p.W := by
  have he : p.W = p.x v+r v := by unfold W x r;ring
  linarith [h.r_c,h.x_z,p.nc.nn]

theorem Margin.A (h : p.Margin v) (ha : p.big = false) : p.t-v < 95 := by
  have he := h.x_z
  simp [x,Xsize,ha] at he
  linarith [p.zp]

def Eligible (V : ℝ → ℝ) (n : ℕ) :=
  96 ≤ V n ∨ (n = 131 ∧ 104 ≤ (131:ℝ)-V 131) ∨ n = 178

theorem select (V : ℝ → ℝ) (h0 : V 0 = 0) (hv : Monotone V)
    (hs : ∀ a b, a ≤ b → V b - V a ≤ b-a) :
    ∃ p : Test, p.Margin (V p.t) := by
  classical
  let S := (range 179).filter (Eligible V)
  have hn : S.Nonempty := ⟨178,mem_filter.mpr ⟨by simp,Or.inr (Or.inr rfl)⟩⟩
  let n := S.min' hn
  obtain ⟨hn',hit⟩ := mem_filter.mp (show n ∈ S from S.min'_mem hn)
  have hn0 : n < 179 := mem_range.mp hn'
  have hnt : (n:ℝ) ≤ 178 := by exact_mod_cast (show n ≤ 178 by omega)
  have prev (k : ℕ) (hk : k < n) : ¬ Eligible V k := by
    intro he
    exact hk.not_ge (S.min'_le k (mem_filter.mpr ⟨mem_range.mpr (hk.trans hn0),he⟩))
  have hn1 : 0 < n := by
    by_contra! hz
    have he : n = 0 := by omega
    norm_num [Eligible,he,h0] at hit
  have hx := prev (n-1) (by omega)
  have hpre : V (n-1:ℝ) < 96 := by
    have e : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub hn1,Nat.cast_one]
    rw [←e]
    exact lt_of_not_ge (fun e => hx (Or.inl e))
  have h97 : V n < 97 := by linarith [hs (n-1) n (by linarith)]
  have hlim : V n ≤ n := by linarith [hs 0 n (by positivity)]
  by_cases h : 96 ≤ V n
  · let w := (195-(n:ℝ))/2
    let z : ℝ := (⌈w⌉₊:ℝ)+1
    have hw : 0 ≤ w := by unfold w;linarith
    have hz1 : w+1 ≤ z := add_le_add (Nat.le_ceil w) le_rfl
    have hz2 : z < w+2 := by unfold z;linarith [Nat.ceil_lt_add_one hw]
    unfold w at hz1 hz2
    have hz : z ≤ 51 := by
      have hh : w ≤ 50 := by unfold w;linarith
      have hu : (⌈w⌉₊:ℝ) ≤ 50 := by exact_mod_cast (Nat.ceil_le.mpr (by norm_num;assumption) :
        ⌈w⌉₊ ≤ 50)
      unfold z;linarith
    let p : Test := ⟨n,z,0,false,NatTime.nat _,(NatTime.nat _).add NatTime.one,NatTime.zero,
      by linarith,by linarith,by change (95:ℝ) ≤ n;linarith,by linarith,by unfold Xsize;norm_num;constructor <;> linarith⟩
    exact ⟨p,by constructor <;> simp [p,r,x,Xsize] <;> linarith⟩
  · rcases hit with he|⟨he,hv'⟩|he
    · contradiction
    · let p : Test := ⟨131,103,49,true,⟨131,by norm_num⟩,⟨103,by norm_num⟩,⟨49,by norm_num⟩,
        by norm_num,by norm_num,by norm_num,by norm_num,by norm_num [Xsize]⟩
      subst n
      have hnn := hv (show (0:ℝ) ≤ 131 by norm_num)
      exact ⟨p,by constructor <;> simp [p,r,x,Xsize] <;> linarith⟩
    · let p : Test := ⟨178,80,2,true,⟨178,by norm_num⟩,⟨80,by norm_num⟩,⟨2,by norm_num⟩,
        by norm_num,by norm_num,by norm_num,by norm_num,by norm_num [Xsize]⟩
      have ha : 131 < n := by omega
      have hh : 131-V 131 < 104 := lt_of_not_ge (fun z => prev 131 ha (Or.inr (Or.inl ⟨rfl,z⟩)))
      have hnn := hv (show (131:ℝ) ≤ 178 by norm_num)
      rw [he] at h
      norm_num at h
      exact ⟨p,by constructor <;> simp [p,r,x,Xsize] <;> linarith⟩

end Test
end OFT.Pair
