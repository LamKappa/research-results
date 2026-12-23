import StaticCore.BitSerial

namespace OnlineRTSP.Bit
open Stack

variable {A B I : Type}

theorem flatten_fold (l : List (List A)) (init : List A) :
    l.foldl (fun u v => u++v) init = init++l.flatten := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons,ih,List.flatten_cons,List.append_assoc]

theorem rep_plus (n m : Nat) (a : A) :
    List.replicate n a ++ List.replicate m a = List.replicate (n+m) a := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.cons_append,ih,Nat.succ_add,List.replicate_succ]

theorem rep_times (n m : Nat) (a : A) :
    (List.replicate n (List.replicate m a)).flatten = List.replicate (n*m) a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,ih,rep_plus,Nat.succ_mul,Nat.add_comm]

variable [Codec A] [Codec B] {n : I → Nat} {s : I → Expr} {l : I → List A} {u v : I → Nat}

theorem width_flatten (l : List (List A)) : width l.flatten ≤ width l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have := width_append a l.flatten
    rw [List.flatten_cons,width_cons];omega

theorem Ready.flatten {f : I → List (List A)} (h : Ready n s f) :
    Ready n s (fun i => (f i).flatten) := by
  have short : SmallSteps n f (fun _ => ([] : List A)) (fun _ u v => u++v) := by
    apply (h.reindex AtStep.i).bound.le
    intro j
    simp only [AtStep.acc,flatten_fold,List.nil_append]
    exact Nat.le_trans (width_flatten _) j.prev_le
  exact (h.foldWith (h.nil _) short (fun v u _ => u.append v)).same
    (fun i => by simp only [flatten_fold,List.nil_append])

theorem Ready.flatMap (h : Ready n s l) {f : I → A → List B}
    (step : ∀ {z : Member l → Expr},
      Ready (fun j => n j.i) z (fun j => j.a) →
      Ready (fun j => n j.i) z (fun j => s j.i) →
      Ready (fun j => n j.i) z (fun j => f j.i j.a)) :
    Ready n s (fun i => (l i).flatMap (f i)) :=
  (h.mapWith f step).flatten.same (fun _ => List.flatMap_def.symm)

def Unary (n : I → Nat) (s : I → Expr) (u : I → Nat) :=
  Ready n s (fun i => List.replicate (u i) ())

theorem Ready.unary (h : Ready n s l) : Unary n s (fun i => (l i).length) := h.countAs
theorem Unary.asList (h : Unary n s u) : Ready n s (fun i => List.replicate (u i) ()) := h
theorem Unary.bound (h : Unary n s u) : Bounded n u :=
  h.asList.lengthBound.le (fun i => by simp)
theorem Unary.value (h : Unary n s u) : Ready n s u :=
  h.asList.length.same (fun _ => List.length_replicate)
theorem Unary.plus (h : Unary n s u) (g : Unary n s v) : Unary n s (fun i => u i+v i) :=
  (h.asList.append g.asList).same (fun i => rep_plus (u i) (v i) ())
theorem Unary.times (h : Unary n s u) (g : Unary n s v) : Unary n s (fun i => u i*v i) :=
  (h.asList.copies g.asList).flatten.same (fun i => by
    rw [List.length_replicate,rep_times])
theorem Unary.poly (h : Unary n s u) (p : Poly) : Unary n s (fun i => p.atN (u i)) := by
  induction p with
  | const j => exact h.asList.const (List.replicate j ())
  | var => exact h
  | plus _ _ a b => exact a.plus b
  | times _ _ a b => exact a.times b

theorem Unary.recover (h : Unary n s n) (f : Ready n s u) (g : Bounded n u) :
    Unary n s u := by
  obtain ⟨p,m⟩ := g
  apply ((h.poly p).asList.take f).same
  intro i
  rw [List.take_replicate,Nat.min_eq_left (m i)]

theorem Unary.reindex (h : Unary n s u) {J : Type} (p : J → I) :
    Unary (fun j => n (p j)) (fun j => s (p j)) (fun j => u (p j)) := h.asList.reindex p

theorem Unary.after (h : Unary n s u) {z : I → Expr} (x : Ready n z s) :
    Unary n z u := h.asList.after x

theorem Unary.copies (h : Unary n s u) {v : I → A} (g : Ready n s v) :
    Ready n s (fun i => List.replicate (u i) (v i)) :=
  (h.asList.copies g).same (fun i => by rw [List.length_replicate])

end OnlineRTSP.Bit
