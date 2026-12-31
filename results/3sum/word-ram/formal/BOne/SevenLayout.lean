import BOne.SevenChoice
import BOne.Instantiate

/-! Transport the random construction to the actual displacement group
and the exact views used by the two dictionaries. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace BOne.Seven
open Finset
open scoped Classical BigOperators

variable {I X T G : Type} [Fintype I] [DecidableEq I] [Fintype X]
  [AddCommGroup T] [AddCommGroup G] {k : ℕ}
  (D : Seeds I X T k) (E : G ≃+ T × Tail X)

def spin (r : I → S) : Equiv.Perm (I × S) where
  toFun z := (z.1,r z.1 + z.2)
  invFun z := (z.1,z.2 - r z.1)
  left_inv z := by simp
  right_inv z := by simp

def turnBy (d : G) : I → S := Word3.Orbit.matrix D.1 (E d).2

def plan : BOne.Layout T (I × S) G where
  mask t := source (D.2 t)
  constant t u := (count_source _).trans (count_source _).symm
  shift := (AddMonoidHom.fst _ _).comp E.toAddMonoidHom
  turn d := spin (turnBy D E d)
  idle x := by simp [turnBy,spin]
  comp d e x := by simp [turnBy,spin,add_assoc]

theorem crossing_plan (d : G) (t : T) :
    (plan D E).cross d t =
      crossings (D.2 t) (D.2 ((E d).1+t)) (turnBy D E d) := by
  let L := plan D E
  let r := turnBy D E d
  have eq : (L.next d t \ L.mask t).map (L.turn d).toEmbedding =
      source (D.2 ((E d).1+t)) \ turned (D.2 t) r := by
    ext u
    obtain ⟨i,j⟩ := u
    rw [mem_map]
    constructor
    · rintro ⟨⟨a,b⟩,h,h'⟩
      change (a,r a+b) = (i,j) at h'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
      rw [mem_sdiff,L.next_mem] at h
      rw [mem_sdiff]
      refine ⟨h.1,?_⟩
      have h₀ : (a,b) ∉ source (D.2 t) := h.2
      simpa [turned,source,maskSet,mem_shift] using h₀
    · rw [mem_sdiff]
      rintro ⟨ha,hb⟩
      refine ⟨(i,j-r i),mem_sdiff.mpr ⟨?_,?_⟩,?_⟩
      · rw [L.next_mem]
        change (i,r i + (j-r i)) ∈ source (D.2 ((E d).1+t))
        simpa using ha
      · change (i,j-r i) ∉ source (D.2 t)
        simpa [turned,source,maskSet,mem_shift] using hb
      · change (i,r i+(j-r i)) = (i,j)
        simp
  rw [←count_crossings,←eq,card_map];rfl

variable [Fintype T] [Fintype G] [DecidableEq X]

theorem moment_exact (p : Bool) :
    (𝔼 d : G, 𝔼 t : T, base p ^ (plan D E).cross d t) = score D p := by
  rw [Finset.expect_comm]
  apply Word3.Orbit.avg_congr
  intro t
  let f (u : T × Tail X) := base p ^ crossings (D.2 t) (D.2 u.1) (Word3.Orbit.matrix D.1 u.2)
  rw [← Word3.Orbit.avg_pair f]
  let e := E.toEquiv.trans (Equiv.prodCongr (Equiv.addRight t) (Equiv.refl _))
  exact Fintype.expect_equiv e _ f fun d => by rw [crossing_plan];rfl

theorem sum_moments (p : Bool) :
    (∑ d : G, ∑ t : T, base p ^ (plan D E).cross d t) =
      score D p * Fintype.card T * Fintype.card G := by
  rw [← moment_exact D E p]
  simp_rw [Fintype.expect_eq_sum_div_card,div_eq_mul_inv,←sum_mul]
  have ht : 0 < (Fintype.card T:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hg : 0 < (Fintype.card G:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  field_simp

def views (L : BOne.Layout T (I × S) G) : ℕ :=
  ∑ d : G, ∑ t : T, 2^(Fintype.card (I × S)-L.cross d t)
def holes (L : BOne.Layout T (I × S) G) : ℕ :=
  ∑ d : G, ∑ t : T, 2^L.cross d t

theorem holes_eq : (holes (plan D E) : ℝ) =
    score D true * Fintype.card T * Fintype.card G := by
  rw [← sum_moments D E true]
  simp [holes,base]

theorem views_eq : (views (plan D E) : ℝ) =
    2^Fintype.card (I × S) * (score D false * Fintype.card T * Fintype.card G) := by
  rw [← sum_moments D E false]
  simp only [views,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat,mul_sum]
  refine sum_congr rfl fun d _ => sum_congr rfl fun t _ => ?_
  have h : (plan D E).cross d t ≤ Fintype.card (I × S) := card_le_univ _
  simp only [base,Bool.false_eq_true,ite_false,div_pow,one_pow,←mul_div_assoc,mul_one]
  rw [eq_div_iff (by positivity),←pow_add,Nat.sub_add_cancel h]

end BOne.Seven
