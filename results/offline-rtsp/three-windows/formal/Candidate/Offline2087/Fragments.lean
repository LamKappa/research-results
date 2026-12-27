import Candidate.Offline2087.Trail

namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network
variable {V : Type} [DecidableEq V] {H : List V} {o : V} {bs : List (Graph V)}

def Chapters (H : List V) (bs : List (Graph V)) := ∀ g ∈ bs, Excursion H g

theorem Chapters.packed (v : Chapters H bs) : Packed H bs.flatten := by
  induction bs with
  | nil => exact ⟨fun _ => rfl,by intros _ _ _ e h;contradiction⟩
  | cons g bs ih => exact (v g (.head _)).packed.append (ih (fun _ k => v _ (.tail _ k)))

theorem Chapters.prefix {a : Graph V} {x : Edge V} {b : Graph V}
    (v : Chapters H bs) (r : o ∈ H) (eq : bs.flatten=a++x::b) :
    Repairable H (a++[stop x]) 2 := by
  induction bs generalizing a with
  | nil =>
    have := List.append_eq_nil_iff.mp eq.symm
    simp at this
  | cons g bs ih =>
    have u := v g (.head _)
    have q : Chapters H bs := fun _ k => v _ (.tail _ k)
    rw [List.flatten_cons] at eq
    rcases List.append_eq_append_iff.mp eq with ⟨z,j,p⟩ | ⟨z,j,p⟩
    · rw [j,List.append_assoc]
      exact (u.packed.repair 0).append (ih q p)
    · cases z with
      | nil =>
        rw [List.append_nil] at j
        rw [List.nil_append] at p
        have k : Repairable H ([]++[stop x]) 2 := ih q (by exact p.symm)
        rw [←j];exact (u.packed.repair 0).append k
      | cons e z =>
        obtain ⟨rfl,_⟩ := List.cons.inj p
        obtain ⟨v,_,f⟩ := u.rooted
        rw [j] at f
        exact Trail.fragment (a:=[]) (b:=a) (c:=z) f r

theorem Chapters.sectionRepair {pre a : Graph V} {x : Edge V} {b : Graph V}
    (v : Chapters H bs) (r : o ∈ H) (eq : bs.flatten=pre++(a++x::b)) :
    Repairable H (a++[stop x]) 4 := by
  induction bs generalizing pre with
  | nil =>
    have := List.append_eq_nil_iff.mp eq.symm
    simp at this
  | cons g bs ih =>
    have u := v g (.head _)
    have q : Chapters H bs := fun _ k => v _ (.tail _ k)
    rw [List.flatten_cons] at eq
    rcases List.append_eq_append_iff.mp eq with ⟨z,_,p⟩ | ⟨z,j,p⟩
    · exact ih q p
    · obtain ⟨v,_,f⟩ := u.rooted
      rw [j] at f
      obtain ⟨e,_,t⟩ := f.split
      have cut := t.repair r
      rcases List.append_eq_append_iff.mp p.symm with ⟨c,l,h⟩ | ⟨c,l,h⟩
      · rw [l,List.append_assoc]
        exact cut.append (q.prefix r h)
      · cases c with
        | nil =>
          rw [List.append_nil] at l
          rw [List.nil_append] at h
          have k : Repairable H ([]++[stop x]) 2 := q.prefix r (b:=b) (by exact h.symm)
          rw [←l];exact cut.append k
        | cons y c =>
          obtain ⟨rfl,_⟩ := List.cons.inj h
          rw [l] at t
          exact (Trail.fragment (a:=[]) (b:=a) (c:=c) t r).weaken (by decide)

theorem real_repairs {a : Graph V} {x : Edge V} (v : Chapters H bs) (r : o ∈ H)
    (e : selected bs.flatten a x) : Repairable H (a++[stop x]) 4 := by
  obtain ⟨p,q,t⟩ := selected_embed e
  have c : Chapters H (bs++bs) := fun g h => (List.mem_append.mp h).elim (v g) (v g)
  rw [List.append_assoc] at t
  apply c.sectionRepair r (pre:=p) (b:=q)
  rwa [List.flatten_append]

def Diameter (d : Space V) (D : Rat) := ∀ x y, d.d x y ≤ D
omit [DecidableEq V] in
theorem overhead {d : Space V} {D : Rat} (dia : Diameter d D)
    (l : Graph V) : sumOn l (fare d) ≤ (l.length:Rat)*D := by
  rw [←sumOn_constant]
  exact sumOn_mono l (fun _ _ => dia ..)

omit [DecidableEq V] in
theorem stop_fee (d : Space V) (a : Graph V) (x : Edge V) :
    sumOn (a++[stop x]) (fare d) = sumOn a (fare d) := by
  rw [sum_append];change _+(d.d x.1 x.1+0) = _
  rw [d.diag,Rat.add_zero,Rat.add_zero]

omit [DecidableEq V] in
theorem stop_seen (a : Graph V) (x : Edge V) : sources (a++[stop x])=sources (a++[x]) := by
  rw [sources,sources,List.map_append,List.map_append];rfl

theorem trimmed (v : Chapters H bs) (r : o ∈ H)
    {a : Graph V} {x : Edge V} (e : selected bs.flatten a x)
    {d : Space V} {D : Rat} (dia : Diameter d D) :
    ∃ q : Graph V, q.length ≤ 4 ∧ Packed H (a++[stop x]++q) ∧
      sumOn (a++[stop x]++q) (fare d) ≤ sumOn a (fare d) + 4*D := by
  obtain ⟨q,n,h⟩ := real_repairs v r e
  refine ⟨_,n,h,?_⟩
  rw [sum_append,stop_fee]
  have t := Rat.natCast_le_natCast.mpr n
  rw [Rat.natCast_ofNat] at t
  exact Rat.add_le_add_left.mpr (Rat.le_trans (overhead dia q)
    (Rat.mul_le_mul_of_nonneg_right t (Rat.le_trans (d.pos o o) (dia ..))))

end Offline2087.Quota
