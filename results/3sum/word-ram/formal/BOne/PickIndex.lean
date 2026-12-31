import BOne.StoredMenus
import BOne.OneWord

/-! Test every menu entry, retaining the earliest successful
one, including a defined zero default if no entry succeeds. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 8200
set_option synthInstance.maxSize 8192
namespace BOne.MenuCode
open Word3 Word3.Ram Word3.Rank Word3.Rank.FieldRam BOne.Arrays
variable {X Y : Type} {C : Ram.Context X} {E : Ram.Context Y} {π : Y → X}
    {p K : ℕ} [hp : Fact p.Prime] {d n : X → ℕ}
    {r : (x : X) → Fin (n x) → Index p (d x) K}

variable {q : (x : X) → Rank.Index p (d x) K → Bool}

def flag (b : Bool) : ℤ := if b then 1 else 0

def choice {p d K : ℕ} [Fact p.Prime] (f : Rank.Index p d K → Bool) (t : ℕ) :=
  (((List.range' t (height p d K - t)).map (atRow p d K)).find? f).getD (0,0)

def pick {p d K : ℕ} [Fact p.Prime] (f : Rank.Index p d K → Bool) :=
  ((order p d K).find? f).getD (0,0)

theorem picked (d K : ℕ) (f : Rank.Index p d K → Bool) :
    choice f 0 = pick f := by
  simp [pick,choice,row_order,List.range_eq_range']

theorem advance (d K : ℕ) (f : Rank.Index p d K → Bool)
    (i : Fin (height p d K)) :
    (serial (choice f i.val):ℤ) =
      if f (atRow p d K i.val) then (i.val:ℤ) else (serial (choice f (i.val+1)):ℤ) := by
  have t : height p d K - i.val = (height p d K - (i.val+1))+1 := by omega
  rw [choice,t,List.range'_succ,List.map_cons,List.find?_cons]
  cases e : f (atRow p d K i.val)
  · simp [choice]
  · simp [encode i.isLt]

def track (q : (x : X) → Rank.Index p (d x) K → Bool)
    (x : X) (i : ℕ) (_ : Fin 1) := (serial (choice (q x) i):ℤ)

theorem track_safe (w : Width C d) :
    Iter.Safe C (fun x => height p (d x) K) (M:=fun _ => 1) (track q) := by
  obtain ⟨k,hk⟩ := (height_read p K w).word
  refine ⟨k,fun x i _ j => ?_⟩
  rw [track,Int.natAbs_natCast]
  exact (below _).le.trans (hk _)

theorem start (q : (x : X) → Rank.Index p (d x) K → Bool) (x : X) (j : Fin 1) :
    track q x (height p (d x) K) j = 0 := by
  simp [track,choice,zero]

theorem flag_read {b : X → Bool} (h : Ram.Fast C (fun x => flag (b x))) :
    Tests C (fun x => b x = true) := by
  have v : Tests C (fun x => flag (b x) = 1) := h.eq (.const C 1)
  exact v.change fun x => by cases e : b x <;> simp [flag]

end BOne.MenuCode
