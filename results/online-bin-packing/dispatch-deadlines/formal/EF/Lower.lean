import EF.Existence
import EF.Reserve

noncomputable section
namespace OBP.EF
namespace Five

def a (t H e : ℝ) : Item := ⟨t,H,1/2-e/2⟩
def b (t e : ℝ) : Item := ⟨t,t,1/2-e⟩
def c (t e : ℝ) : Item := ⟨t,t+1,2*e⟩
def d (t H e : ℝ) : Item := ⟨t,H,3*e⟩

def block (t H e : ℝ) (xs : List Item) :=
  b t e :: d t H e :: b t e :: c t e :: a t H e :: xs

def time (k : ℕ) : ℝ := 2*(k+1:ℝ)
def rounds (H e : ℝ) : ℕ → List Item
  | 0 => []
  | k+1 => block (time k) H e (rounds H e k)

variable {A : Online} {xs : List Item} {m : ℕ} {t e H : ℝ}

theorem play (hA : IsEF A) (g : Ready A xs m t)
    (ht : 0 ≤ t) (hh : t < H) (he : 0 < e) (hu : e ≤ 1/13) :
    Ready A (block t H e xs) (m+3) (t+2) := by
  let i := a t H e
  let j := c t e
  let k := b t e
  let l := d t H e
  have p : Prefix xs t := ⟨g.1,g.2.1⟩
  have pi := p.more (x:=i) ht rfl hh.le (by dsimp [i,a]; linarith) (by dsimp [i,a]; linarith)
  have pj := pi.more (x:=j) ht rfl (by simp [j,c]) (by dsimp [j,c]; linarith)
      (by dsimp [j,c]; linarith)
  have ks : 0 < k.s := by dsimp [k,b]; linarith
  have ku : k.s ≤ 1 := by dsimp [k,b]; linarith
  have pk := pj.more (x:=k) ht rfl le_rfl ks ku
  have pl := pk.more (x:=l) ht rfl hh.le (by dsimp [l,d]; linarith) (by dsimp [l,d]; linarith)
  have pm := pl.more (x:=k) ht rfl le_rfl ks ku
  have act := hA.obeys
  have dead := g.2.2.1
  have ei := (act _ _ pi.1).new (dead.block rfl)
  have sj := act _ _ pj.1
  rw [ei] at sj
  have ej := sj.only (by
    constructor
    · simp [j,c,i,a]; linarith
    · simpa [i,a,j,c] using hh.le) (dead.block rfl)
  have non : ¬Can (j ::ₘ {i}) k := by
    intro h
    have v := h.1
    simp [i,a,j,c,k,b] at v
    linarith
  have sk := act _ _ pk.1
  rw [ej] at sk
  have ek := sk.new (List.forall_mem_cons.mpr ⟨non,dead.block rfl⟩)
  have sl := act _ _ pl.1
  rw [ek] at sl
  have el := sl.head (by
    constructor
    · simp [l,d,k,b]; linarith
    · simp [k,b,l,d]) (by
      intro pre v post h hv hc
      have hb := hc {k} (by simp) (by
        constructor
        · simp [l,d,k,b]; linarith
        · simp [k,b,l,d])
      obtain ⟨z,hz,hd⟩ := hb k (by simp)
      have hm : v ∈ (j ::ₘ {i}) :: A.run xs := by rw [h]; simp
      rcases List.mem_cons.mp hm with rfl|mem
      · simp only [Multiset.mem_cons,Multiset.mem_singleton] at hz
        rcases hz with rfl|rfl
        · simp [j,c,k,b] at hd; linarith
        · dsimp [i,a,k,b] at hd
          exact hh.not_ge hd
      exact dead.block (x:=l) rfl _ mem hv)
  have sm := act _ _ pm.1
  rw [el] at sm
  have non2 : ¬Can (l ::ₘ {k}) k := by
    intro h; have v := h.1
    simp [l,d,k,b] at v; linarith
  have em := sm.new (List.forall_mem_cons.mpr
    ⟨non2,List.forall_mem_cons.mpr ⟨non,dead.block rfl⟩⟩)
  change Ready A (k :: l :: k :: j :: i :: xs) _ _
  refine ⟨pm.1,fun y hy => (pm.2 y hy).trans (by linarith),?_,?_⟩
  · rw [em]
    simp only [Dead,List.forall_mem_cons]
    exact ⟨⟨k,by simp,by dsimp [k,b]; linarith⟩,
      ⟨k,by simp,by dsimp [k,b]; linarith⟩,
      ⟨j,by simp,by dsimp [j,c]; linarith⟩,dead.later (by linarith)⟩
  · simp [em,g.2.2.2]

theorem online (hA : IsEF A) (n : ℕ) (hh : time n ≤ H)
    (he : 0 < e) (hu : e ≤ 1/13) : Ready A (rounds H e n) (3*n) (time n) := by
  induction n with
  | zero => simpa [rounds] using Ready.nil A (time 0)
  | succ n ih =>
    have htime : time (n+1) = time n+2 := by simp [time]; ring
    rw [htime] at hh ⊢
    rw [rounds,Nat.mul_succ]
    exact play hA (ih (by linarith)) (by unfold time; positivity) (by linarith) he hu

open Multiset
theorem offline (n : ℕ) (hs : time n ≤ t) :
    ∃ r p q : Bin, (rounds H e n : Bin) = r + (p+q) ∧ Full n r ∧
      Uniform t H (1/2-e/2) n p ∧ Uniform t H (3*e) n q := by
  induction n with
  | zero => exact ⟨0,0,0,by simp [rounds],Full.nil,.zero ..,.zero ..⟩
  | succ n ih =>
    have h : time n ≤ t := by simp [time] at hs ⊢; linarith
    obtain ⟨r,p,q,eq,fr,up,uq⟩ := ih h
    let i := a (time n) H e
    let j := c (time n) e
    let k := b (time n) e
    let l := d (time n) H e
    have f : Full 1 (k ::ₘ k ::ₘ {j}) := by
      apply Full.single (t:=time n)
      · simp [Covers,k,j,b,c]
      · simp [k,j,b,c]; ring
    refine ⟨r+(k ::ₘ k ::ₘ {j}),p+{i},q+{l},?_,fr.add f,
      up.join (.single h le_rfl rfl),uq.join (.single h le_rfl rfl)⟩
    change k ::ₘ l ::ₘ k ::ₘ j ::ₘ i ::ₘ (rounds H e n : Bin) = _
    rw [eq]
    simp only [← singleton_add,add_assoc,add_comm,add_left_comm]

end Five

theorem lower : Lower := by
  intro n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  let e := 1 / (6*(n:ℝ)+1)
  have he : 0 < e := by unfold e; positivity
  have hsum : (6*(n:ℝ)+1) * e = 1 := by
    dsimp [e]; field_simp
  have hu : e ≤ 1/13 := by linarith [mul_le_mul_of_nonneg_right hn' he.le]
  let t := Five.time (2*n)
  let H := t + ((n+1:ℕ):ℝ)
  have ht : 0 ≤ t := by unfold t Five.time; positivity
  let xs := Five.rounds H e (2*n)
  let ys := points t e (n+1) xs
  have onl (A : Online) (h : IsEF A) :
      Ready A ys (3*(2*n) + (n+1)) (t+↑(n+1)) := by
    have g : Ready A xs (3*(2*n)) t :=
      Five.online h _ (by change t ≤ H; unfold H; exact le_add_of_nonneg_right (by positivity)) he hu
    exact g.points h.obeys ht he (by linarith) _
  have hv := (onl algorithm isEF).1
  refine ⟨ys,hv,?_,fun A h => ?_⟩
  · obtain ⟨r,a,b,eq,fr,ua,ub⟩ := Five.offline (e:=e) (H:=H) (2*n) (t:=t) le_rfl
    obtain ⟨p,ep,hc,hp⟩ := split_points (e:=e) xs (n+1) (show t+↑(n+1) ≤ H from le_rfl)
    have ra : Rows t H (1-e) n a := by
      rw [Nat.mul_comm] at ua
      have rr := ua.rows
      rw [show (↑(2:ℕ):ℝ)*(1/2-e/2) = 1-e by norm_num; ring] at rr
      exact rr
    have rb : Rows t H (1-e) 1 b := by
      have hvb := ub.volume
      push_cast at hvb
      simpa using (Rows.cons ub.2.1 (show vol b = 1-e by linarith)
        (Rows.nil (t:=t) (H:=H) (c:=1-e)))
    have last := (ra.join rb).finish hc hp
    apply Full.exact _ hv
    change Full _ (points t e (n+1) xs : Bin)
    rw [ep,show (xs : Bin) = r+(a+b) from eq,add_assoc,
        show 3*n+1 = 2*n+(n+1) by omega]
    exact fr.add last
  · rw [cost,(onl A h).2.2.2]; omega

end OBP.EF
