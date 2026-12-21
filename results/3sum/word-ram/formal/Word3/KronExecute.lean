import Word3.Machine

/-!
Executable, bounded replay for the shared RAM. Fuel bounds interpreter recursion,
not charged RAM time. The time in the returned pair is the actual Run clock.
Neither fuel nor the resource checks are available as branches to the program.
-/

namespace Word3.Kron.Replay

open Word3.Ram
abbrev Memory := Array Int

def read (a : Memory) (i : Nat) : Int := a[i]?.getD 0

def accessDec (i : Instr) (s r : Nat) (m : Store) : Decidable (i.access s r m) := by
  cases i <;> unfold Instr.access <;> infer_instance

def execute (I : Store) (r s w : Nat) : Nat → Code → Memory → Option (Memory × Nat)
  | 0, _, _ => none
  | _+1, .skip, a => some (a,1)
  | _+1, .atom i, a =>
    let m := read a
    letI := accessDec i s r m
    if i.access s r m ∧ (i.value I m).natAbs ≤ w then
      some (a.setIfInBounds (i.dest m) (i.value I m),16)
    else none
  | f+1, .seq c d, a =>
    match execute I r s w f c a with
    | none => none
    | some (b,t) =>
      match execute I r s w f d b with
      | none => none
      | some (e,u) => some (e,t+u+1)
  | f+1, .test i c d, a =>
    if i < s then
      match execute I r s w f (if read a i = 0 then c else d) a with
      | none => none
      | some (b,t) => some (b,t+3)
    else none
  | f+1, .loop i c, a =>
    if i < s then
      if read a i = 0 then some (a,3) else
        match execute I r s w f c a with
        | none => none
        | some (b,t) =>
          match execute I r s w f (.loop i c) b with
          | none => none
          | some (e,u) => some (e,t+u+4)
    else none

variable {I m n : Store} {r s w t f i : Nat} {c : Code} {a b : Memory}

theorem read_set (hi : i < a.size) (v : Int) :
    read (a.setIfInBounds i v) = Ram.set (read a) i v := by
  funext j
  by_cases h : i = j
  · subst j; simp [read, Ram.set, hi]
  · simp [read, Ram.set, h, Ne.symm h]

theorem complete (hr : Run I r s w c m n t) (hs : a.size = s) (hm : read a = m)
    (hf : t ≤ f) :
    ∃ b, execute I r s w f c a = some (b,t) ∧ b.size = s ∧ read b = n := by
  induction hr generalizing a f with
  | skip =>
    cases f with
    | zero => omega
    | succ => exact ⟨a, rfl, hs, hm⟩
  | @atom m i ha hw =>
    cases f with
    | zero => omega
    | succ f =>
      have hx : i.dest (read a) < a.size := by rw [hm, hs]; exact Instr.bound ha
      refine ⟨a.setIfInBounds (i.dest (read a)) (i.value I (read a)), ?_, by simpa using hs, ?_⟩
      · simp only [execute, hm, ha, hw, and_self, ↓reduceIte]
      · rw [read_set hx, hm]
        rfl
  | seq _ _ ih jh =>
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨x, hx, hsx, hmx⟩ := ih (f := f) hs hm (by omega)
      obtain ⟨y, hy, hsy, hmy⟩ := jh (f := f) hsx hmx (by omega)
      exact ⟨y, by simp only [execute, hx, hy], hsy, hmy⟩
  | test hi _ ih =>
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨x, hx, hsx, hmx⟩ := ih (f := f) hs hm (by omega)
      exact ⟨x, by simp only [execute, hi, ↓reduceIte, hm, hx], hsx, hmx⟩
  | stop hi hz =>
    cases f with
    | zero => omega
    | succ f => exact ⟨a, by simp only [execute, hi, hm, hz, ↓reduceIte], hs, hm⟩
  | next hi hn _ _ ih jh =>
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨x, hx, hsx, hmx⟩ := ih (f := f) hs hm (by omega)
      obtain ⟨y, hy, hsy, hmy⟩ := jh (f := f) hsx hmx (by omega)
      exact ⟨y, by simp only [execute, hi, hm, hn, ↓reduceIte, hx, hy], hsy, hmy⟩

theorem sound (hs : a.size = s) (h : execute I r s w f c a = some (b,t)) :
    b.size = s ∧ Run I r s w c (read a) (read b) t := by
  induction f generalizing c a b t with
  | zero => simp [execute] at h
  | succ f ih =>
    cases c with
    | skip =>
      simp only [execute, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨hs, .skip⟩
    | atom i =>
      simp only [execute] at h
      split at h
      · rename_i hcheck
        obtain ⟨ha, hw⟩ := hcheck
        have hx : i.dest (read a) < a.size := by rw [hs]; exact Instr.bound ha
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [read_set hx]
        exact ⟨by simpa using hs, .atom ha hw⟩
      · contradiction
    | seq c d =>
      rw [execute] at h
      cases he : execute I r s w f c a with
      | none => simp [he] at h
      | some u =>
        obtain ⟨x,l⟩ := u
        cases hg : execute I r s w f d x with
        | none => simp [he,hg] at h
        | some v =>
          obtain ⟨y,k⟩ := v
          simp only [he,hg, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          obtain ⟨hsx,hx⟩ := ih hs he
          obtain ⟨hsy,hy⟩ := ih hsx hg
          exact ⟨hsy, .seq hx hy⟩
    | test i c d =>
      rw [execute] at h
      split at h
      · rename_i hi
        cases he : execute I r s w f (if read a i = 0 then c else d) a with
        | none => simp [he] at h
        | some u =>
          obtain ⟨x,l⟩ := u
          simp only [he, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          obtain ⟨hsx,hx⟩ := ih hs he
          exact ⟨hsx, .test hi hx⟩
      · contradiction
    | loop i c =>
      rw [execute] at h
      split at h
      · rename_i hi
        split at h
        · rename_i hz
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨hs, .stop hi hz⟩
        · rename_i hn
          cases he : execute I r s w f c a with
          | none => simp [he] at h
          | some u =>
            obtain ⟨x,l⟩ := u
            cases hg : execute I r s w f (.loop i c) x with
            | none => simp [he,hg] at h
            | some v =>
              obtain ⟨y,k⟩ := v
              simp only [he,hg, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl,rfl⟩ := h
              obtain ⟨hsx,hx⟩ := ih hs he
              obtain ⟨hsy,hy⟩ := ih hsx hg
              exact ⟨hsy, .next hi hn hx hy⟩
      · contradiction

end Word3.Kron.Replay
