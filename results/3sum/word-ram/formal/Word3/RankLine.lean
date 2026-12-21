import Word3.RankMemory

namespace Word3.Rank.Deploy
open Word3.Ram DotRam
variable {a b c n r s w : ℕ} {m : Store}

def mix (extend : Bool) (x y : ℤ) (c : ℕ) : ℤ :=
  if extend then x*(c : ℤ)+y else x+c

structure Allowed (extend : Bool) (x y : ℤ) (c w : ℕ) : Prop where
  source : x.natAbs ≤ w
  old : extend = true → y.natAbs ≤ w
  temp : extend = true → (x*(c : ℤ)).natAbs ≤ w
  result : (mix extend x y c).natAbs ≤ w

def mixCode (extend : Bool) : Code :=
  if extend then Raw.next (.bin 14 .mul 14 1) <|
    Raw.next (.load 15 2) (.atom (.bin 14 .add 14 15))
  else .atom (.bin 14 .add 14 1)

def lineBody (extend : Bool) : Code :=
  .seq (.seq (.atom (.load 14 0)) (mixCode extend)) <|
  Raw.next (.store 2 14) <|
  Raw.next (.bin 0 .add 0 4) <|
  Raw.next (.bin 2 .add 2 4) <|
  .atom (.bin 3 .sub 3 4)

def line (extend : Bool) := Raw.next (.const 4 1) (.loop 3 (lineBody extend))

structure LineState (m : Store) (a b c n : ℕ) : Prop where
  src : m 0 = a
  coeff : m 1 = c
  dest : m 2 = b
  left : m 3 = n
  one : m 4 = 1

variable {extend : Bool}

theorem mix_run (I : Store) (r : ℕ) (ha : 22 ≤ a) (ha' : a < s) (hb : 22 ≤ b) (hb' : b < s)
    (h : LineState m a b c n) (ok : Allowed extend (m a) (m b) c w) :
    ∃ out time, Run I r s w (.seq (.atom (.load 14 0)) (mixCode extend)) m out time ∧
      time ≤ 67 ∧ out 14 = mix extend (m a) (m b) c ∧
      ∀ i, i < 14 ∨ 16 ≤ i → out i = m i := by
  let u := set m 14 (m a)
  have r₁ : Run I r s w (.atom (.load 14 0)) m u 16 :=
    atom_value (i := .load 14 0) (z := m a)
      (by simp [Instr.access,h.src];omega) (by rw [Instr.value,h.src,Int.toNat_natCast]) ok.source
  cases extend with
  | false =>
    let y := set u 14 (mix false (m a) (m b) c)
    have r₂ : Run I r s w (mixCode false) u y 16 :=
      atom_value (i := .bin 14 .add 14 1) (z := mix false (m a) (m b) c)
        (by simp [Instr.access];omega) (by simp [Instr.value,Op.eval,u,Ram.set,h.coeff,mix]) ok.result
    exact ⟨_,_,.seq r₁ r₂,by decide,set_same _ _ _,fun i hi =>
      (set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))⟩
  | true =>
    let v := set u 14 (m a * c)
    let z := set v 15 (m b)
    let y := set z 14 (mix true (m a) (m b) c)
    have r₂ : Run I r s w (.atom (.bin 14 .mul 14 1)) u v 16 :=
      atom_value (i := .bin 14 .mul 14 1) (z := m a*c)
        (by simp [Instr.access];omega) (by simp [Instr.value,Op.eval,u,Ram.set,h.coeff]) (ok.temp rfl)
    have h₂ : v 2 = b := (set_ne _ _ (by decide)).trans ((set_ne _ _ (by decide)).trans h.dest)
    have r₃ : Run I r s w (.atom (.load 15 2)) v z 16 :=
      atom_value (i := .load 15 2) (z := m b) (by simp [Instr.access,h₂];omega)
        (by rw [Instr.value,h₂,Int.toNat_natCast];exact (set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))) (ok.old rfl)
    have r₄ : Run I r s w (.atom (.bin 14 .add 14 15)) z y 16 :=
      atom_value (i := .bin 14 .add 14 15) (z := mix true (m a) (m b) c)
        (by simp [Instr.access];omega) (by simp [Instr.value,Op.eval,z,v,Ram.set,mix]) ok.result
    exact ⟨_,_,.seq r₁ (.seq r₂ (.seq r₃ r₄)),by decide,set_same _ _ _,fun i hi =>
      (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
        ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))))⟩


theorem line_once (I : Store) (r : ℕ) (hs : s ≤ w) (ha : 22 ≤ a) (ha' : a < s)
    (hb : 22 ≤ b) (hb' : b < s) (hn : n ≤ w)
    (h : LineState m a b c (n+1)) (ok : Allowed extend (m a) (m b) c w) :
    ∃ out time, Run I r s w (lineBody extend) m out time ∧ time ≤ 135 ∧
      LineState out (a+1) (b+1) c n ∧ out b = mix extend (m a) (m b) c ∧
      outside m out b 1 := by
  obtain ⟨u,t,run,ht,hu,hf⟩ := mix_run I r ha ha' hb hb' h ok
  let m₁ := set u b (mix extend (m a) (m b) c)
  let m₂ := set m₁ 0 (↑(a+1) : ℤ)
  let m₃ := set m₂ 2 (↑(b+1) : ℤ)
  let m₄ := set m₃ 3 n
  have h₂ := (hf 2 (by decide)).trans h.dest
  have r₁ : Run I r s w (.atom (.store 2 14)) u m₁ 16 := by
    have rr := atom_value (i := .store 2 14) (I := I) (r := r) (s := s)
      (m := u) (w := w) (z := mix extend (m a) (m b) c)
      (by simp [Instr.access,h₂];omega) hu ok.result
    simpa only [Instr.dest,h₂,Int.toNat_natCast] using rr
  have low (i) (hi : i < 14) : m₁ i = m i :=
    (set_ne _ _ (by omega)).trans (hf _ (by omega))
  have r₂ : Run I r s w (.atom (.bin 0 .add 0 4)) m₁ m₂ 16 :=
    atom_value (i := .bin 0 .add 0 4) (z := ↑(a+1))
      (by simp [Instr.access];omega)
      (by rw [Instr.value,low 0 (by decide),low 4 (by decide),h.src,h.one,Op.eval];omega)
      (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run I r s w (.atom (.bin 2 .add 2 4)) m₂ m₃ 16 :=
    atom_value (i := .bin 2 .add 2 4) (z := ↑(b+1))
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,m₂,Ram.set,low 2 (by decide),low 4 (by decide),h.dest,h.one])
      (by rw [Int.natAbs_natCast];omega)
  have r₄ : Run I r s w (.atom (.bin 3 .sub 3 4)) m₃ m₄ 16 :=
    atom_value (i := .bin 3 .sub 3 4) (z := ↑n)
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,m₃,m₂,Ram.set,low 3 (by decide),low 4 (by decide),h.left,h.one])
      (by rw [Int.natAbs_natCast];omega)
  have late (i) (hi : i=1 ∨ 4 ≤ i) : m₄ i = m₁ i :=
    (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))
  refine ⟨_,_,.seq run (.seq r₁ (.seq r₂ (.seq r₃ r₄))),by omega,?_,
    (late b (by omega)).trans (set_same _ _ _),?_⟩
  · exact ⟨(set_ne _ _ (by decide)).trans ((set_ne _ _ (by decide)).trans (set_same _ _ _)),
      (late 1 (by decide)).trans ((low _ (by decide)).trans h.coeff),
      (set_ne _ _ (by decide)).trans (set_same _ _ _),set_same _ _ _,
      (late _ (by decide)).trans ((low _ (by decide)).trans h.one)⟩
  intro i hi he
  exact (late _ (by omega)).trans ((set_ne _ _ (by omega)).trans (hf _ (by omega)))

theorem line_loop (I : Store) (r : ℕ) (hs : s ≤ w) (ha : 22 ≤ a) (ha' : a+n ≤ s)
    (hb : 22 ≤ b) (hb' : b+n ≤ s) (hdis : a+n ≤ b ∨ b+n ≤ a)
    (h : LineState m a b c n)
    (ok : ∀ i < n, Allowed extend (m (a+i)) (m (b+i)) c w) :
    ∃ out time, Run I r s w (.loop 3 (lineBody extend)) m out time ∧ time ≤ n*139+3 ∧
      (∀ i < n, out (b+i) = mix extend (m (a+i)) (m (b+i)) c) ∧ outside m out b n := by
  induction n generalizing a b m with
  | zero => exact ⟨m,3,.stop (by omega) (by simpa using h.left),by simp,fun i hi => by omega,
      fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨u,t,ru,ht,hreg,he,hf⟩ := line_once I r hs ha (by omega) hb (by omega) (by omega)
      h (by simpa using ok 0 (by omega) : Allowed extend (m a) (m b) c w)
    have src (i) (hi : i < n) : u (a+1+i) = m (a+(i+1)) := by
      rw [show a+1+i=a+(i+1) by omega]
      exact hf _ (by omega) (by omega)
    have dest (i) : u (b+1+i) = m (b+(i+1)) := by
      rw [show b+1+i=b+(i+1) by omega]
      exact hf _ (by omega) (by omega)
    have nextOk (i) (hi : i < n) :
        Allowed extend (u (a+1+i)) (u (b+1+i)) c w := by
      rw [src i hi,dest]
      exact ok _ (by omega)
    obtain ⟨v,t',rv,ht',hvals,hf'⟩ := ih (by omega) (by omega) (by omega)
      (by omega) (by omega) hreg nextOk
    refine ⟨_,_,.next (by omega) (by rw [h.left];omega) ru rv,by omega,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact (hf' _ (by omega) (by omega)).trans he
      | succ k =>
        have hv := hvals k (by omega)
        rw [src _ (by omega),dest,show b+1+k=b+k.succ by omega] at hv
        exact hv
    intro i hi he
    exact (hf' _ hi (by omega)).trans (hf _ hi (by omega))

theorem line_run (I : Store) (r : ℕ) (hs : s ≤ w) (ha : 22 ≤ a) (ha' : a+n ≤ s)
    (hb : 22 ≤ b) (hb' : b+n ≤ s) (hdis : a+n ≤ b ∨ b+n ≤ a)
    (h0 : m 0 = a) (h1 : m 1 = c) (h2 : m 2 = b) (h3 : m 3 = n)
    (ok : ∀ i < n, Allowed extend (m (a+i)) (m (b+i)) c w) :
    ∃ out time, Run I r s w (line extend) m out time ∧ time ≤ n*139+20 ∧
      (∀ i < n, out (b+i) = mix extend (m (a+i)) (m (b+i)) c) ∧ outside m out b n := by
  let u := set m 4 1
  have rr : Run I r s w (.atom (.const 4 1)) m u 16 :=
    atom_value (i := .const 4 1) (z := 1) (by simp [Instr.access];omega) rfl (by simp;omega)
  have reg : LineState u a b c n := by constructor <;> simp [u,Ram.set,h0,h1,h2,h3]
  have hh (j) (hj : 5 ≤ j) : u j = m j := set_ne _ _ (by omega)
  have hsafe (i) (hi : i < n) : Allowed extend (u (a+i)) (u (b+i)) c w := by
    rw [hh _ (by omega),hh _ (by omega)]
    exact ok i hi
  obtain ⟨out,t,run,ht,hv,hf⟩ := line_loop I r hs ha ha' hb hb' hdis reg hsafe
  refine ⟨_,_,.seq rr run,by omega,?_,fun i hi he => (hf _ hi he).trans (hh _ (by omega))⟩
  intro i hi
  rw [hv i hi,hh _ (by omega),hh _ (by omega)]

end Word3.Rank.Deploy
