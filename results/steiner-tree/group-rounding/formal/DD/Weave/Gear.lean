import DD.Weave.Note
namespace DD.Weave
open KSum Finset Early Twig Price Budget Tile Tile.Kind
noncomputable section

def aperture (p L : ℝ) := if p = 0 then 0 else max 0 (p-L)/p

theorem aperture_spec {p x L : ℝ}
    (x0 : 0 ≤ x) (xp : x ≤ p) (xl : x ≤ L) (px : 3*p ≤ 10*x)
    (e : p = x ∨ L = x) :
    let q := aperture p L
    q*p = p-x ∧ 0 ≤ q ∧ q ≤ 7/10 := by
  have p0 := x0.trans xp
  have v : max 0 (p-L) = p-x := by
    rcases e with rfl|rfl
    · rw [max_eq_left (by linarith)];ring
    · exact max_eq_right (by linarith)
  dsimp only [aperture]
  split
  · rename_i z;subst p;have e : x=0 := by linarith
    norm_num [e]
  · rename_i nz
    rw [v,div_mul_cancel₀ _ nz]
    exact ⟨rfl,div_nonneg (sub_nonneg.mpr xp) p0,
      (div_le_iff₀ (lt_of_le_of_ne p0 (Ne.symm nz))).mpr (by linarith)⟩

theorem pick_fraction {p x q : ℝ} (mul : q*p = p-x) (lo : 0 ≤ q)
    (hi : q ≤ 7/10) (p0 : 0 ≤ p) (z : p=0 → q=0) :
    let j := pick (p-x) p
    j < 6 ∧ (Tile.low j:ℝ) ≤ q ∧ q ≤ Tile.roof j := by
  have b := Weave.within (q:=p-x) (t:=p) (by rw [←mul];exact mul_nonneg lo p0)
    (by rw [←mul];linarith [mul_le_mul_of_nonneg_right hi p0])
  dsimp only at b ⊢
  rcases p0.eq_or_lt with a|a
  · have w := z a.symm
    have e : x=0 := by rw [←a] at mul;linarith
    norm_num [w,←a,e,pick,Tile.low,Tile.roof,Tile.aperture]
  · exact ⟨b.1,le_of_mul_le_mul_right (b.2.1.trans_eq mul.symm) a,
      le_of_mul_le_mul_right (mul.trans_le b.2.2) a⟩

theorem is_basic {k : Kind} {t : ℕ} (plain : k.plain) (lo : t ≤ 7 ∨ t=10 ∨ t=11) :
    let n : Note := ⟨t,0⟩
    onState k n ∧ ¬(token k n).delay ∧ ¬(token k n).shut := by
  cases k <;> simp [Kind.plain] at plain
  all_goals
    have z : t < 14 := by omega
    simp [onState,Role.panel,Role.lo,Role.banded,show ¬14 ≤ t from z.not_ge,
      Role.delay,Role.shut,Role.wide,Role.mid,Role.spare,token,Tile.low,roof,
      Kind.plain,Kind.last]
    omega

theorem high_slot {j : ℕ} (lt : j < 4) :
    let n : Note := ⟨14+j,0⟩
    (token N n).hi ∧ (token N n).digit = j ∧ onState N n ∧
      ¬(token N n).delay ∧ ¬(token N n).shut := by
  have z : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases z with rfl|rfl|rfl|rfl <;>
    norm_num [token,Role.hi,Role.digit,Role.banded,onState,Kind.last,Kind.plain,Role.panel,
      Role.lo,Tile.low,Tile.roof,Role.delay,Role.shut,Role.wide,Role.mid,Role.spare]

theorem low_slot {q : ℝ} {j k : ℕ} (m : k ≤ 2) (p : j < 6)
    (l : (Tile.low j:ℝ) ≤ q) (u : q ≤ Tile.roof j) :
    let n : Note := ⟨14+6*k+j,q⟩
    (token Z n).lo ∧ (token Z n).digit = j ∧ (token Z n).quota = k ∧
      onState Z n ∧ ¬(token Z n).delay ∧ ¬(token Z n).shut := by
  let n : Note := ⟨14+6*k+j,q⟩
  have d : (token Z n).lo := by
    change (true && (decide (14 ≤ 14+6*k+j) && decide (14+6*k+j < 32))) = true
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨rfl,by omega,by omega⟩
  have digit : (token Z n).digit = j := by
    dsimp [token,Role.digit,n];omega
  have quota : (token Z n).quota = k := by
    rw [Role.quota,ite_eq_left d];dsimp [token,n];omega
  refine ⟨d,digit,quota,?_,?_,?_⟩
  · change onState Z n
    rw [onState,Role.panel,ite_eq_left d,digit]
    exact ⟨by simp [n,Kind.last];omega,(fun h => by cases h),l,u⟩
  all_goals
    simp [token,Role.delay,Role.shut,Role.wide,Role.mid,Role.spare,Kind.last];omega

theorem normal_note {V : Type} {k : Kind} {t : BTree V} {w L : ℝ} {n : Note}
    (s : onState k n) (free : ¬(token k n).delay) (off : ¬(token k n).shut)
    (fee : n.angle*Late.near t w ≤ max 0 (Late.near t w-L)) : proper k n t w L := by
  have no : ¬(token k n).wide ∧ ¬(token k n).mid ∧ ¬(token k n).spare := by
    unfold Role.delay at free
    simp only [Bool.or_eq_true,not_or] at free;exact ⟨free.1.1,free.1.2,free.2⟩
  exact ⟨s,fee,fun h => (no.1 h).elim,fun h => (no.2.1 h).elim,
    fun h => (no.2.2 h).elim,fun h => (off h).elim⟩
end
end DD.Weave
