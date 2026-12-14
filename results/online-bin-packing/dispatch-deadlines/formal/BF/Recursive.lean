import BF.Jobs

/-! A decreasing number of groups absorbs the exceptional small sizes.
The inductive inventory consists of the incoming small sizes and the
additional medium and small sizes needed for the next offline triples. -/
noncomputable section
namespace OBP.BF
open EF.Batch Multiset

def big (e : ℝ) := 1/2+e
def mid (e : ℝ) := 1/3+e
def small (d : ℝ) := 1/6-d
def high (d e : ℝ) := 1/6+5*d+e
def low (d e : ℝ) := 1/3-5*d-3*e
def up (d e : ℝ) := 1/3+10*d+7*e
def step (d e : ℝ) := 10*d+9*e

variable {d e : ℝ}

theorem one_class (he : 0 < e) (hu : e ≤ 1/250) (n : ℕ) (hn : 0 < n) :
    Jobs e 1 n (replicate n (big e)) := by
  rw [← nsmul_singleton]
  apply Jobs.one hn
  simp [Group,big]; constructor <;> first | constructor <;> linarith | linarith

theorem pair_class {x y : ℝ} (hy : 0 < y) (hx : 0 < x)
    (room : x+y+e ≤ 1) (sx : 1 < x+y+x) (sy : 1 < x+y+y)
    (n : ℕ) (hn : 0 < n) :
    Jobs e 1 n (replicate n x + replicate n y) := by
  rw [← nsmul_singleton, ← nsmul_singleton,← nsmul_add]
  apply Jobs.one hn
  rw [singleton_add]
  refine ⟨by simp,by simpa using room,?_⟩
  rw [forall_mem_cons,sum_cons,sum_singleton]
  exact ⟨⟨hx,sx⟩,fun z hz => by rw [mem_singleton.mp hz]; exact ⟨hy,sy⟩⟩

theorem four_class (he : 0 < e) (hd : 3*e ≤ d) (hu : d+e ≤ 1/250)
    (n : ℕ) (hn : 0 < n) :
    Jobs e 1 n (replicate (4*n) (small d) + replicate n (high d e)) := by
  rw [← nsmul_singleton,mul_nsmul,← nsmul_singleton,← nsmul_add]
  apply Jobs.one hn
  rw [nsmul_singleton]
  have vs : small d ≤ high d e := by unfold small high; linarith
  have ps : 0 < small d := by unfold small; linarith
  have sum : (replicate 4 (small d) + ({high d e} : Bag)).sum =
      4*small d + high d e := by rw [sum_add,sum_replicate,nsmul_eq_mul,sum_singleton]; norm_num
  refine ⟨by simp,?_,?_⟩
  · rw [sum]; unfold small high; linarith
  intro x hx
  rw [sum]
  have v : small d ≤ x := by
    rcases mem_add.mp hx with h|h
    · exact (eq_of_mem_replicate h).ge
    rw [mem_singleton.mp h]; exact vs
  refine ⟨ps.trans_le v,?_⟩
  have id : 4*small d + high d e + small d = 1+e := by unfold small high; ring
  linarith

theorem final_class (he : 0 < e) (hd : 3*e ≤ d) (hu : d+e ≤ 1/250) :
    Jobs e 1 1 (replicate 6 (small d)) := by
  rw [← one_smul ℕ (replicate 6 (small d))]
  apply Jobs.one (by decide)
  refine ⟨by simp,?_,?_⟩
  · rw [sum_replicate,nsmul_eq_mul]; norm_num [small]; linarith
  intro x hx
  rw [eq_of_mem_replicate hx,sum_replicate,nsmul_eq_mul]
  norm_num [small]
  constructor <;> linarith

theorem layers (j : ℕ) (he : 0 < e) (hd : 3*e ≤ d)
    (limit : (10:ℝ)^j*(d+e) ≤ 1/250) :
    ∃ (R : ℕ) (a : Bag), R+4 = 4*4^j ∧
      Jobs e (2*j+1) (R+1) (replicate (6*4^j) (small d) + a) ∧
      Triples e R (replicate R (big e) + a) := by
  induction j generalizing d with
  | zero =>
    simp only [pow_zero,one_mul] at limit
    refine ⟨0,0,by norm_num,?_,?_⟩
    · simpa using final_class he hd limit
    simpa using (Triples.nil (e:=e))
  | succ j ih =>
    have eq : step d e + e = 10*(d+e) := by unfold step; ring
    have li : (10:ℝ)^j*(step d e+e) ≤ 1/250 := by
      rw [eq,← mul_assoc,← pow_succ]; exact limit
    have bd : step d e+e ≤ 1/250 :=
      le_trans (le_mul_of_one_le_left (by rw [eq]; linarith)
        (one_le_pow₀ (show (1:ℝ) ≤ 10 by norm_num))) li
    obtain ⟨R,a,hr,nextJob,tr⟩ := ih (d:=step d e) (by unfold step; linarith) li
    rw [eq] at bd
    let n := 6*4^j
    have hn : 0 < n := by unfold n; positivity
    let x := low d e
    let y := up d e
    let h := high d e
    let s := small (step d e)
    let B := big e
    have xy : 1 < x+y+x := by unfold x y low up; linarith
    have yy : 1 < x+y+y := by unfold x y low up; linarith
    have group1 := pair_class (e:=e) (x:=x) (y:=y) (by unfold y up; linarith)
      (by unfold x low; linarith) (by unfold x y low up; linarith) xy yy n hn
    have group2 := four_class he hd (by linarith) n hn
    have off1 := Triples.many (e:=e) n B x h (by unfold B x h big low high; ring)
    have off2 := Triples.many (e:=e) n B y s (by unfold B y s big up small step; ring)
    let rest := (replicate n x + replicate n h)+(replicate n y + replicate n s)+a
    refine ⟨n+n+R,rest,?_,?_,?_⟩
    · unfold n; rw [pow_succ]; omega
    · rw [show 2*(j+1)+1 = 1+1+(2*j+1) by omega,
        show n+n+R+1=n+n+(R+1) by omega,show 6*4^(j+1) = 4*n by unfold n; ring]
      have hj := (group1.join group2).join nextJob
      convert hj using 1
      unfold rest s h n
      abel
    rw [replicate_add,replicate_add]
    have ot := (off1.join off2).join tr
    convert ot using 1
    unfold rest B; abel

theorem patterns (j : ℕ) :
    ∃ (e : ℝ) (T K : ℕ) (a : Bag), 0 < e ∧ e ≤ 1 ∧
      T+4=10*4^j ∧ K+T+11=27*4^j ∧
      Jobs e (2*j+3) K a ∧ Triples e T a := by
  let e : ℝ := 1/(1000*10^j)
  have he : 0 < e := by unfold e; positivity
  have bound : (10:ℝ)^j*(3*e+e) ≤ 1/250 := by
    have key : (10:ℝ)^j*e = 1/1000 := by unfold e; field_simp
    linarith
  have hu : e ≤ 1/250 := by
    have h := le_mul_of_one_le_left he.le (one_le_pow₀ (n:=j) (show (1:ℝ) ≤ 10 by norm_num))
    linarith
  obtain ⟨R,a,hr,tailJob,ot⟩ := layers j he le_rfl bound
  let n := 6*4^j
  let m := 3*4^j
  let T := n+R
  have hp : 0 < m := by dsimp [m]; positivity
  have ht : 0 < T := by dsimp [T,n]; positivity
  have job1 := one_class he hu T ht
  have job2 := pair_class (e:=e) (x:=mid e) (y:=mid e)
    (by unfold mid; linarith) (by unfold mid; linarith)
    (by unfold mid; linarith) (by unfold mid; linarith) (by unfold mid; linarith) m hp
  have hm : n=m+m := by unfold m n; omega
  rw [← replicate_add,← hm] at job2
  have tri := Triples.many (e:=e) n (big e) (mid e) (small (3*e))
    (by unfold big mid small; ring)
  let pack := replicate T (big e) + replicate n (mid e) + (replicate n (small (3*e)) + a)
  refine ⟨e,T,T+m+(R+1),pack,he,by linarith,?_,?_,?_,?_⟩
  · unfold T n; omega
  · unfold T n m; omega
  · rw [show 2*j+3 = 1+1+(2*j+1) by omega]
    exact (job1.join job2).join tailJob
  unfold pack T
  rw [replicate_add]
  convert tri.join ot using 1
  abel
end OBP.BF
