import Candidate.BlendPrograms
namespace OnlineRTSP.Bit
open Stack Route Network

variable {U : Type} [Codec U] {X pool : List U} {p : Plan U} {P : Rules U}
    {v : Series U} {q : Bundle U} {N M : Nat}

def menuWidth (P : Rules U) (pool : List U) := width (Stored.save pool P.menu)
def packLimit (P : Rules U) (pool : List U) (n : Nat) :=
  (width pool+menuWidth P pool+2)*n+1

theorem ticket_width (full : ∀ x, x ∈ pool) (h : Grants P X v q)
    (m : X.length ≤ N) : width q ≤ packLimit P pool N := by
  have cap : ∀ t ∈ q, width t ≤ width pool+menuWidth P pool+1 := by
    intro t j
    have e := width_mem (h.choice t j)
    have lim : width (P.menu t.1) ≤ menuWidth P pool := saved_at _ (full _)
    have := width_mem (full t.1)
    change width (t.1,t.2) ≤ _
    rw [width_pair];omega
  have length := h.assigns.length_eq
  rw [List.length_map] at length
  exact Nat.le_trans (width_list cap) (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.le_refl _))

theorem series_width (full : ∀ x, x ∈ pool) (v : Series U) :
    width v ≤ (width pool+7)*(placements v).length+1 := by
  induction v with
  | nil => simp [placements,width_nil]
  | cons p l ih =>
    have b := width_list (l:=p.2.2) (M:=width pool) (fun x _ => width_mem (full x))
    have q := width_mem (full p.2.1)
    have m := width_bool p.1
    have a := Nat.mul_le_mul_right p.2.2.length (show width pool+1 ≤ width pool+7 by omega)
    rw [width_cons,marks_cons,List.length_append,Nat.mul_add,marks,nodes,List.length_map,
      List.length_cons,Nat.mul_succ]
    have step : width p=width p.1+(width p.2.1+width p.2.2+1)+1 := by
      change width (p.1,p.2.1,p.2.2)=_
      rw [width_pair,width_pair]
    omega

def planLimit (P : Rules U) (pool : List U) (m n : Nat) :=
  (width pool+7)*n+1+packLimit P pool m+1

theorem plan_width (full : ∀ x, x ∈ pool) (law : Legal P X p)
    (sites : X.length ≤ M) (size : (placements p.1).length ≤ N) :
    width p ≤ planLimit P pool M N := by
  have l := series_width full p.1
  have ticket := ticket_width full law.choices sites
  change width (p.1,p.2) ≤ _
  rw [width_pair,planLimit]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_trans l
    (Nat.add_le_add (Nat.mul_le_mul_left _ size) (Nat.le_refl _))) ticket) (Nat.le_refl _)

variable [DecidableEq U]
omit [Codec U] in
theorem count_quotes (P : Rules U) (v : Series U) (X : List U) (k : Nat) :
    (quotes P v k X).length ≤ (X.length*k+1)*(X.length*k+1) := by
  cases X with
  | nil => simp [quotes]
  | cons x X =>
    rw [quotes]
    apply Nat.le_trans (shelf_length ..)
    rw [quoteKeys,Geo.cart_length,bins,List.length_range,List.length_cons];omega

theorem quotes_width (full : ∀ x, x ∈ pool) (h : X.length ≤ N) (P : Rules U) (v : Series U) (k : Nat) :
    width (quotes P v k X) ≤ (packLimit P pool N+1)*((N*k+1)*(N*k+1))+1 := by
  apply Nat.le_trans (width_list (fun r m => ticket_width full (issued _ _ _ _ r m) h))
  have le := Nat.add_le_add (Nat.mul_le_mul_right k h) (Nat.le_refl 1)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans (count_quotes ..)
    (Nat.mul_le_mul le le))) (Nat.le_refl _)

end OnlineRTSP.Bit
