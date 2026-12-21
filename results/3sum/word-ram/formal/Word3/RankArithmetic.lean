import Word3.RankScalar

namespace Word3.Rank.Scalar.Calc
open Word3.Ram
variable {A : Type} {C : Context A} {f g z : A → ℕ}

def add (u : Calc C f) (v : Calc C g) : Calc C (fun x => f x + g x) :=
  u.bin v .add (fun x => by simp [Op.eval]) (fun x => by
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul];omega)

def mul (u : Calc C f) (v : Calc C g) : Calc C (fun x => f x * g x) :=
  u.bin v .mul (fun x => by simp [Op.eval]) (fun x => Nat.mul_le_mul (by omega) (by omega))

private theorem bitBound (a b c : ℕ) (hc : c ≤ 1) : c ≤ (a+1)*(b+1) :=
  hc.trans (Nat.mul_pos (by omega) (by omega))

def lt (u : Calc C f) (v : Calc C g) : Calc C (fun x => if f x < g x then 1 else 0) :=
  u.bin v .lt (fun x => by simp [Op.eval]) (fun x => bitBound _ _ _ (by split <;> omega))

def eq (u : Calc C f) (v : Calc C g) : Calc C (fun x => if f x = g x then 1 else 0) :=
  u.bin v .eq (fun x => by simp [Op.eval]) (fun x => bitBound _ _ _ (by split <;> omega))

def div (u : Calc C f) (v : Calc C g) : Calc C (fun x => f x / g x) :=
  u.bin v .div (fun x => by
    by_cases h : g x = 0
    · simp [Op.eval,h]
    · simp [Op.eval,h,Int.natCast_ediv]) (fun x =>
      (Nat.div_le_self _ _).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))))

def mod (u : Calc C f) (v : Calc C g) (h : ∀ x, 0 < g x) :
    Calc C (fun x => f x % g x) :=
  u.bin v .mod (fun x => by simp [Op.eval,(h x).ne',Int.natCast_emod]) (fun x =>
    (Nat.mod_le _ _).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))))

def subLe (u : Calc C f) (v : Calc C g) (h : ∀ x, g x ≤ f x) :
    Calc C (fun x => f x - g x) :=
  u.bin v .sub (fun x => by rw [Op.eval,Int.ofNat_sub (h x)]) (fun x =>
    (Nat.sub_le _ _).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))))

def branch (u : Calc C f) (v : Calc C g) (k : Calc C z) :
    Calc C (fun x => if f x = 0 then g x else z x) where
  word := max v.word k.word
  bound x := by
    split
    · exact (v.bound x).trans (power_mono (C.two x) (le_max_left _ _))
    · exact (k.bound x).trans (power_mono (C.two x) (le_max_right _ _))
  build a ha :=
    let U := u.build a ha
    let V := v.build a ha
    let K := k.build a ha
    let m := max U.exp (max V.exp K.exp)
    {code := .seq U.code (.test a V.code K.code)
     span := U.span + V.span + K.span + 1
     exp := m+8
     run := fun x st I r s w rst hs hw => by
       have hB := C.two x
       have hot := overhead hB m
       have hU := power_mono hB (show U.exp ≤ m by unfold m;omega)
       have hV := power_mono hB (show V.exp ≤ m by unfold m;omega)
       have hK := power_mono hB (show K.exp ≤ m by unfold m;omega)
       obtain ⟨st₁,t₁,r₁,c₁,p₁,g₁⟩ := U.run x st I r s w rst (by omega) (by omega)
       by_cases hz : f x = 0
       · obtain ⟨st₂,t₂,r₂,c₂,p₂,g₂⟩ := V.run x st₁ I r s w (C.after rst ha p₁) (by omega) (by omega)
         have h : Run I r s w (.test a V.code K.code) st₁ st₂ (t₂+3) :=
           .test (by omega) (by simp [g₁,hz]; exact r₂)
         exact ⟨_,_,.seq r₁ h,by omega,p₁.trans p₂,by simpa [hz] using g₂⟩
       · obtain ⟨st₂,t₂,r₂,c₂,p₂,g₂⟩ := K.run x st₁ I r s w (C.after rst ha p₁) (by omega) (by omega)
         have h : Run I r s w (.test a V.code K.code) st₁ st₂ (t₂+3) :=
           .test (by omega) (by simp [g₁,hz]; exact r₂)
         exact ⟨_,_,.seq r₁ h,by omega,p₁.trans p₂,by simpa [hz] using g₂⟩}

def cond (u : Calc C f) (v : Calc C g) (k : Calc C z) :
    Calc C (fun x => if f x = 1 then g x else z x) :=
  ((u.eq (const C 1)).branch k v).congr fun x => by by_cases h : f x = 1 <;> simp [h]

def sub (u : Calc C f) (v : Calc C g) : Calc C (fun x => f x - g x) :=
  let capped := (u.lt v).branch v u
  (u.subLe capped (fun x => by by_cases h : f x < g x <;> simp [h]; omega)).congr
    fun x => by by_cases h : f x < g x <;> simp [h]; omega

end Word3.Rank.Scalar.Calc
