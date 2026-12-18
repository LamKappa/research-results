import RP.Tempo.SyncTrace
namespace Tempo.Joint
open QCode

def bill (m : Scale) (t : Record) := (t.map fun z => m.fee z.1 z.2).sum

theorem join (m : Scale) (x y : Word) (u v : Record) :
    bill m ((x,y)::(u++v)) = m.fee x y + (bill m u + bill m v) := by simp [bill]

def Within (m : Scale) (y : Word) (t : Record) (r : Result) :=
  r.1=y ∧ bill m t ≤ r.2

def Aux (m : Scale) (a : Program) (env base l y : Word) (t : Record) :=
  ∀ n,l.length ≤ n → Within m y t (walkAux m (a.run m) env base n l)
def Metered (m : Scale) (p : Program) (x y : Word) (t : Record) :=
  Within m y t (p.run m x) ∧
  match p with
  | .walk a => Aux m a (first x) (first (rest x)) (rest (rest x)) y t
  | _ => True

variable {m : Scale} {a b p : Program} {env base l x y z : Word} {u v t : Record}
theorem metered (h : Aux m a env base l y t) :
    Metered m (.walk a) (ask env base l) y t := by
  unfold Metered
  simp only [Program.run,pay,ask,first_pair,rest_pair]
  have he := h _ le_rfl
  exact ⟨⟨he.1,he.2.trans (Nat.le_add_right ..)⟩,h⟩

theorem get_aux (h : Metered m (.walk a) (ask env base l) y t) :
    Aux m a env base l y t := by
  simpa only [ask,first_pair,rest_pair] using h.2

theorem start (m : Scale) (a : Program) (env base : Word) :
    Aux m a env base [] base [(ask env base [],base)] := by
  intro n _
  cases n <;> simp [Within,walkAux,pay,bill]

theorem more_aux (h : Aux m a env base l y u)
    (hs : Within m z v (a.run m (ask env x y))) :
    Aux m a env base (pair x l) z ((ask env base (pair x l),z)::(u++v)) := by
  intro n hn
  have he : (pair x l) ≠ [] := by simp [pair,QCode.link]
  have hl : l.length+1≤n := (by simp [pair,QCode.link] at hn;omega)
  cases n with
  | zero => omega
  | succ n =>
    have ht := h n (by omega)
    rw [walkAux,ite_eq_right he]
    simp only [Within,first_pair,rest_pair,pay,ht.1,hs.1,join,true_and]
    have := ht.2
    have := hs.2
    omega

theorem Trace.accounts (h : Trace p x y t) (m : Scale) : Metered m p x y t := by
  induction h with
  | op => simp [Metered,Within,Program.run,pay,bill]
  | seq _ _ ia ib =>
    obtain ⟨⟨he,hu⟩,_⟩ := ia
    obtain ⟨⟨hf,hv⟩,_⟩ := ib
    simp only [Metered,Within,Program.run,pay,join,he,hf,true_and,and_true]
    omega
  | fork _ _ ia ib =>
    obtain ⟨⟨he,hu⟩,_⟩ := ia
    obtain ⟨⟨hf,hv⟩,_⟩ := ib
    simp only [Metered,Within,Program.run,pay,join,he,hf,true_and,and_true]
    omega
  | yes _ _ ia ib =>
    obtain ⟨⟨he,hu⟩,_⟩ := ia
    obtain ⟨⟨hf,hv⟩,_⟩ := ib
    simp only [Metered,Within,Program.run,pay,join,he,hf,ite_true,true_and,and_true]
    omega
  | no _ _ ia ib =>
    obtain ⟨⟨he,hu⟩,_⟩ := ia
    obtain ⟨⟨hf,hv⟩,_⟩ := ib
    have h₁ : ([0]:Word) ≠ [1] := by simp
    simp only [Metered,Within,Program.run,pay,join,he,hf,ite_eq_right h₁,true_and,and_true]
    omega
  | nil => exact metered (start m _ _ _)
  | more _ _ ia ib => exact metered (more_aux (get_aux ia) ib.1)

theorem entry_charge {z : Word × Word} (h : z ∈ t) :
    m.fee z.1 z.2 ≤ bill m t := by
  induction t with
  | nil => contradiction
  | cons a t ih =>
    have he : bill m (a::t)=m.fee a.1 a.2+bill m t := by simp [bill]
    rw [he]
    rcases List.mem_cons.mp h with rfl|ht
    · exact Nat.le_add_right ..
    exact (ih ht).trans (Nat.le_add_left ..)

theorem length_bound (m : Scale) (t : Record) : t.length ≤ bill m t := by
  induction t with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have h₁ : 1 ≤ m.fee a.1 a.2 := (Nat.le_add_left ..).trans (m.rent _ _)
    have he : bill m (a::t)=m.fee a.1 a.2+bill m t := by simp [bill]
    rw [he,List.length_cons];omega

end Tempo.Joint
