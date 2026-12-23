import StaticCore.Kruskal
namespace OnlineRTSP.Network
variable {V : Type} [DecidableEq V]

def gate (p : Marking V) (e : Edge V) (x : Rat) :=
  if p.label e.1=p.label e.2 then 0 else x

def mass (p : Marking V) (l : Graph V) (x : Edge V → Rat) :=
  sumOn l (fun e => gate p e (x e))

def remainder (p : Marking V) (l : Graph V) (x w : Edge V → Rat) (t : Rat) :=
  sumOn l (fun e => gate p e (x e*(w e-t)))

def pay (l : Graph V) (x w : Edge V → Rat) := sumOn l (fun e => x e*w e)

structure Fractional (vs roots : List V) (r : V) (l : Graph V) (x : Edge V → Rat) : Prop where
  support : Local vs l
  pos : ∀ e ∈ l, 0 ≤ x e
  crosses : ∀ p, Recognized vs roots r p → (p.free.length:Rat) ≤ mass p l x

variable {vs roots : List V} {r : V} {l : Graph V} {x w : Edge V → Rat} {p : Marking V}

theorem rem_lower (h : Fractional vs roots r l x)
    {t : Rat} (le : ∀ e, Within vs e → different p e → t ≤ w e) :
    0 ≤ remainder p l x w t := by
  suffices ∀ u : Graph V, u ⊆ l → 0 ≤ remainder p u x w t from this l (fun _ v => v)
  intro u
  induction u with
  | nil => exact fun _ => Rat.le_refl
  | cons e es ih =>
    intro sub
    have v := ih (fun _ m => sub (.tail _ m))
    have d : 0 ≤ gate p e (x e*(w e-t)) := by
      unfold gate;split
      · exact Rat.le_refl
      · have m := sub (List.mem_cons_self ..)
        have a := le e (h.support e m) (by assumption)
        exact Rat.mul_nonneg (h.pos e m) (by grind)
    change _ ≤ gate _ _ _ + remainder p es x w t
    grind

theorem rem_shift (h : Fractional vs roots r l x) {t : Rat} {u : Edge V}
    (ok : Recognized vs roots r p) (active : t ≤ w u)
    (least : ∀ e, Within vs e → different p e → w u ≤ w e) :
    remainder (link r p u) l x w (w u) + (p.free.length:Rat)*(w u-t) ≤
      remainder p l x w t := by
  have a := Rat.mul_le_mul_of_nonneg_right (h.crosses p ok) (show 0 ≤ w u-t by grind)
  apply Rat.le_trans (Rat.add_le_add_left.mpr a)
  unfold mass remainder
  rw [←sum_scale,←sumOn_add]
  apply sumOn_mono
  intro e m
  by_cases eq : p.label e.1 = p.label e.2
  · have q : (link r p u).label e.1=(link r p u).label e.2 := by simp [link,eq]
    simp only [gate,q,eq,ite_true];grind
  · have pos := least e (h.support e m) eq
    have k := Rat.mul_nonneg (h.pos e m) (show 0 ≤ w e-w u by grind)
    simp only [gate,eq,ite_false]
    split <;> grind

theorem greedy_price (h : Fractional vs roots r l x)
    (ok : Recognized vs roots r p) (n : Nat) (cnt : p.free.length=n)
    {t : Rat} (le : ∀ e, Within vs e → different p e → t ≤ w e) :
    sumOn (kruskal vs r w n p) w ≤ remainder p l x w t+n*t := by
  induction n generalizing p t with
  | zero =>
    have u := rem_lower h le
    rw [kruskal]
    change 0 ≤ remainder p l x w t+0*t
    grind
  | succ n ih =>
    obtain ⟨e,out,v,z,sm⟩ := step_selected ok cnt w
    have q := rem_shift h ok (le e v z) sm
    have ⟨valid,b⟩ := linked ok v z
    have remaining := ih valid (by omega)
      (t:=w e) (fun f loc diff => sm f loc (remains_different _ _ _ _ diff))
    rw [kruskal,out]
    rw [cnt,Rat.natCast_add] at q
    change w e+sumOn (kruskal vs r w n (link r p e)) w ≤ remainder p l x w t+((n+1:Nat):Rat)*t
    rw [Rat.natCast_add]
    grind

theorem forest_cost (h : Fractional vs roots r l x)
    (root : r ∈ roots) (incl : roots ⊆ vs) (nd : vs.Nodup)
    (nonnegative : ∀ e, Within vs e → 0 ≤ w e) :
    sumOn (rootedForest vs roots r w) w ≤ pay l x w := by
  have ok := start_valid root incl nd
  have p := greedy_price h ok _ rfl (fun e m _ => nonnegative e m)
  rw [Rat.mul_zero,Rat.add_zero] at p
  apply Rat.le_trans p
  apply sumOn_mono
  intro e m
  have x := Rat.mul_nonneg (h.pos e m) (nonnegative _ (h.support e m))
  unfold gate;split <;> grind

end OnlineRTSP.Network
