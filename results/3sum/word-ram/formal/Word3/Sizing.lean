import Word3.Scale
import Word3.RankThreshold

/-! Genuine dimension choices: every row count is an integer ceiling.
The eventual threshold depends only on fixed program constants. -/
namespace Word3.Scale

def len (p m t : ℕ) := Nat.clog p (2^(t*m))
def prefixRows (p m : ℕ) := len p m S + len p m Head + len p m End
def bandRows (p m : ℕ) := len p m Tag + len p m Rest
def tailRows (p m : ℕ) := len p m Y
def unit (m a : ℕ) := 2^(m*a)
def outer (m a n : ℕ) := number (unit m a) n
def root (m a v : ℕ) := (unit m a)^v
def volume (m a v : ℕ) := root m a v ^ precision

structure LargeBlock (p m : ℕ) : Prop where
  primeSize : 512 ≤ p
  positive : 0 < m
  range : p ≤ 2^m

variable {p m a v n b z κ : ℕ}

theorem root_eq (m a v : ℕ) : root m a v = 2^(m*(a*v)) := by
  unfold root unit
  rw [← pow_mul,Nat.mul_assoc]

theorem length_le (h : LargeBlock p m) (t : ℕ) :
    2^(t*m) ≤ p^len p m t ∧ p^len p m t ≤ 2^((t+1)*m) := by
  have hbig := h.primeSize
  have hp : 1 < p := by omega
  refine ⟨Nat.le_pow_clog hp _,?_⟩
  by_cases hz : 0 < t*m
  · have he : 1 < 2^(t*m) := Nat.one_lt_pow hz.ne' (by decide)
    have hh : 0 < len p m t := Nat.clog_pos hp he
    have hx : p^(len p m t).pred < 2^(t*m) := Nat.pow_pred_clog_lt_self hp he
    calc
      _ = p^(len p m t).pred*p := by rw [← pow_succ, show (len p m t).pred+1=len p m t from Nat.succ_pred_eq_of_pos hh]
      _ ≤ 2^(t*m)*2^m := Nat.mul_le_mul hx.le h.range
      _ = _ := by rw [← pow_add,Nat.add_mul,Nat.one_mul]
  · have ht : t*m=0 := by omega
    simp [len,ht,Nat.add_mul]
    exact Nat.one_le_pow _ _ (by decide)

def Sized (p l z t : ℕ) : Prop := z^t ≤ p^l ∧ p^l ≤ z^(t+1)

theorem axis (h : LargeBlock p m) (t a v : ℕ) :
    Sized p (len p m t*(a*v)) (root m a v) t := by
  obtain ⟨hl,hu⟩ := length_le h t
  unfold Sized
  rw [pow_mul,root_eq]
  constructor
  · exact (by rw [← pow_mul,show m*(a*v)*t=t*m*(a*v) by ring,pow_mul]
              exact Nat.pow_le_pow_left hl _)
  · exact (Nat.pow_le_pow_left hu _).trans_eq
        (by rw [←pow_mul,←pow_mul];congr 1;ring)

theorem pref_band (h : LargeBlock p m) (a v : ℕ) :
    let z := root m a v
    z^H ≤ p^(prefixRows p m*(a*v)) ∧ p^(prefixRows p m*(a*v)) ≤ z^(H+3) ∧
    z^D ≤ p^(bandRows p m*(a*v)) ∧ p^(bandRows p m*(a*v)) ≤ z^(D+2) ∧
    z^Y ≤ p^(tailRows p m*(a*v)) ∧ p^(tailRows p m*(a*v)) ≤ z^(Y+1) := by
  intro z
  have s := axis h S a v
  have f := axis h Head a v
  have g := axis h End a v
  have t := axis h Tag a v
  have r := axis h Rest a v
  have w := axis h Y a v
  unfold prefixRows bandRows
  simp only [Nat.add_mul, pow_add p]
  refine ⟨?_,?_,?_,?_,w⟩
  · have q := Nat.mul_le_mul (Nat.mul_le_mul s.1 f.1) g.1
    rw [← pow_add,←pow_add] at q
    exact q
  · have q := Nat.mul_le_mul (Nat.mul_le_mul s.2 f.2) g.2
    rw [← pow_add (root m a v),←pow_add (root m a v)] at q
    exact q
  · have q := Nat.mul_le_mul t.1 r.1
    rw [←pow_add] at q
    exact q
  · have q := Nat.mul_le_mul t.2 r.2
    rw [←pow_add (root m a v)] at q
    exact q

theorem dimensions (h : LargeBlock p m) (hv : Fits (unit m a) n (root m a v)) :
    Rank.Dimensions p n (prefixRows p m*(a*v)) (bandRows p m*(a*v))
      (tailRows p m*(a*v)) (volume m a v) reserve := by
  obtain ⟨s,f,g,t,r,w⟩ := pref_band h a v
  have hz := Nat.zero_lt_of_lt hv.positive
  refine ⟨h.primeSize,?_,?_,?_,?_,by decide⟩
  · rw [pow_add]
    refine (Nat.mul_le_mul f t).trans ?_
    rw [←pow_add]
    exact (Nat.pow_le_pow_right hz (by decide : H + 3 + (D+2) ≤ reserve-1)).trans hv.large
  · exact (w.trans ((Nat.pow_le_pow_right hz (by decide : Y+1 ≤ reserve-1)).trans hv.large)).trans
      (by simpa using Nat.pow_le_pow_right (show 0 < n from
        (Nat.pow_pos hz).trans_le hv.large) (by decide : 1 ≤ 2))
  · rw [pow_add p, pow_add p, Nat.mul_comm 2, pow_mul p _ 2]
    have y := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left s 2) g) r
    rw [←pow_mul,←pow_add,←pow_add] at y
    unfold volume
    rw [←pow_mul]
    exact y
  · have a' := Nat.pow_le_pow_left hv.enough (reserve+1)
    rw [←pow_mul, Nat.mul_comm reserve, pow_mul] at a'
    exact a'

end Word3.Scale
