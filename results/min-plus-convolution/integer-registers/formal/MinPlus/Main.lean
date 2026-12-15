import MinPlus.Loop
import Bridge
namespace MinPlus
open RealT4
noncomputable section
def depth (l : ℕ) := (bits l+1)/2
def side (l : ℕ) := 2^depth l
def pad (l : ℕ) := side l * side l

theorem sizes (l : ℕ) : l < pad l ∧ pad l ≤ 4*(l+1) := by
  have hlo := fits_bits l
  have hhi := bits_small l
  unfold pad side
  rw [← pow_add]
  constructor
  · exact hlo.trans_le (Nat.pow_le_pow_right (by decide) (by unfold depth; omega))
  · have h := Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show depth l + depth l ≤ bits l + 1 by unfold depth; omega)
    rw [pow_succ] at h
    omega

def size (A B : List ℤ) := A.length + B.length
def frame (A B : List ℤ) : Frame :=
  let l := size A B
  ⟨depth l, Signed.m A B+2*depth l+5, Signed.X A B, Signed.Y A B (pad l)⟩

theorem good (A B : List ℤ) : (frame A B).Good := by
  let l := size A B
  have e : pad l = 2^(2*depth l) := by unfold pad side; rw [← pow_add,two_mul]
  have h : (frame A B).H = 2^(Signed.m A B+2*depth l+5) := rfl
  refine ⟨?_,fun i => (Signed.X_bits A B i).trans_le ?_,
    fun q => (Signed.Y_bits A B (pad l) q).trans_le ?_⟩
  · change 4*pad l < _
    rw [h,e, show 4=2^2 by rfl,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · rw [h]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [h]; exact Nat.pow_le_pow_right (by decide) (by omega)

def program (A B : List ℤ) : Run (List Signed.Out) :=
  let f := frame A B
  let p := f.loop f.w f.zeroes
  let c := f.batch 0 f.d p.val (f.fill 0 0) f.zeroes
  let out := Signed.outputs A B f.b (fun k g => rd p.val (k*f.b+g))
    (fun k g => rd c.val (k*f.b+g))
  ⟨out, p.cost+c.cost+16*f.scan⟩

def bound (f : Frame) := f.w*f.roundPrice + f.budget + 17*f.scan

theorem end_to_end (A B : List ℤ) :
    Signed.Solved A B (program A B).val ∧ (program A B).cost ≤ bound (frame A B) := by
  let f := frame A B
  have hf := good A B
  have hn : A.length+B.length ≤ f.b*f.b := (sizes (size A B)).1.le
  let p := f.loop f.w f.zeroes
  obtain ⟨hp,ht⟩ := Frame.loop_ok hf (Frame.init hf)
  change f.optimal 0 p.val at hp
  change p.cost ≤ f.scan + f.w*f.roundPrice at ht
  have hcost := Frame.cost_batch hf (Frame.allsafe hf hp (by decide : 0<2) (by decide : 0<2)) 0 f.d
  have index : ∀ k, k < Signed.slots A B → ∀ g, g < f.b → k*f.b+g < f.n := by
    intro k hk g hg
    have hk' : k < f.N := by
      change k < f.b*f.b
      unfold Signed.slots at hk; split at hk <;> omega
    have h := Nat.mul_le_mul_right f.b hk'
    rw [Nat.succ_mul] at h
    unfold Frame.n; omega
  constructor
  · apply Signed.outputs_ok f.bp hn
    · intro k hk g hg
      have he := hp _ (index k hk g hg)
      change Diag.Best (f.U (f.a k g % f.b)) (f.V (f.a k g / f.b) (f.a k g % f.b))
        f.b 0 (rd p.val (f.a k g)) at he
      rw [f.mod_a hg,f.div_a hg] at he
      exact he
    · intro k hk g hg
      have he := Frame.final_read hf hp (index k hk g hg)
      rw [show k*f.b+g = f.a k g from rfl, f.mod_a hg,f.div_a hg] at he
      exact he
  · change p.cost + (f.batch 0 f.d p.val (f.fill 0 0) f.zeroes).cost + 16*f.scan ≤ bound f
    change (f.batch 0 f.d p.val (f.fill 0 0) f.zeroes).cost ≤ f.budget at hcost
    unfold bound
    omega

end
end MinPlus
