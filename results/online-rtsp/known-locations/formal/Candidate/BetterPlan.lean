import Candidate.RoutePrices
namespace OnlineRTSP.Route
open Network
variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}
variable {P : Rules V} {r r' f f' : Bundle V}
    {z z' l h p : Plan V} {A B C β : Rat}


def slots (X : List V) (p : Plan V) := 2*(placements p.1).length+4*X.length
def scoreKey (P : Rules V) (p : Plan V) :=
  (signature p.1,(placements p.1).length,units P true p.1,units P false p.1,expense p.2,reserve p.2)

structure Better (P : Rules V) (X : List V) (p z : Plan V) (over : Rat) : Prop where
  exactPorts : signature z.1=signature p.1
  positions : (placements z.1).length ≤ slots X p
  legal : Legal P X z
  first : expense z.2 ≤ expense p.2
  second : reserve z.2 ≤ reserve p.2
  gain : reward p.2 ≤ reward z.2
  length : ∀ b, rounded P b z.1 ≤ rounded P b p.1+over+(slots X p:Rat)*P.grid

theorem Better.loosen (v : Better P X p z A) (le : A ≤ B) : Better P X p z B := by
  refine {v with length:=?_}
  intro a;have := v.length a;grind

theorem Better.rank (v : Better P X p z A) : z.1.length=p.1.length := by
  rw [←portSize,v.exactPorts,portSize]

theorem Better.keep (v : Better P X p z A) (legal : Legal P X z')
    (key : scoreKey P z'=scoreKey P z) (gain : reward z.2 ≤ reward z'.2) :
    Better P X p z' A := by
  simp only [scoreKey,Prod.mk.injEq] at key
  obtain ⟨a,b,r,t,i,j⟩ := key
  refine ⟨a.trans v.exactPorts,by rw [b];exact v.positions,legal,by rw [i];exact v.first,
    by rw [j];exact v.second,Rat.le_trans v.gain gain,?_⟩
  intro c
  apply Rat.le_trans _ (v.length c)
  unfold rounded
  cases c
  · rw [t];exact Rat.le_refl
  · rw [r];exact Rat.le_refl

theorem slots_union {r f g : Bundle V} (m : (X++Y).Perm Z) (w0 : Weave u v w e) :
    slots Z (w,g)=slots X (u,r)+slots Y (v,f) := by
  have h := m.length_eq
  rw [List.length_append] at h
  simp only [slots,w0.positions];omega

theorem receipt_left (c : V → Bool) (r : Bundle V) :
    (restrictLabels c r++restrictLabels (fun i => !c i) r).Perm r :=
  List.filter_append_perm (fun x : Record V => c x.1) r

theorem Better.attach {g : Bundle V}
    (a0 : Better P X (u,r) z A) (a1 : Better P Y (v,f) z' B)
    (size : (X++Y).Perm Z) (paid : (r++f).Perm g)
    (orig : Weave u v w e) (rebuilt : Weave z.1 z'.1 a e)
    (sig : signature a=signature w) :
    Better P Z (w,g) (a,z.2++z'.2) (A+B) := by
  have cap : slots Z (w,g) = slots X (u,r)+slots Y (v,f) := slots_union size orig
  refine ⟨sig,?_,Legal.join a0.legal a1.legal size rebuilt,?_,?_,?_,?_⟩
  · rw [cap];exact Nat.le_trans (Nat.le_of_eq rebuilt.positions)
      (Nat.add_le_add a0.positions a1.positions)
  · change totalBits Route.first _ ≤ totalBits Route.first g
    rw [←Join.total_perm paid,totalBits_append,totalBits_append]
    exact Nat.add_le_add a0.first a1.first
  · change totalBits Route.second _ ≤ totalBits Route.second g
    rw [←Join.total_perm paid,totalBits_append,totalBits_append]
    exact Nat.add_le_add a0.second a1.second
  · change sumOn g Route.gain ≤ sumOn (z.2++z'.2) Route.gain
    rw [←sum_perm paid,sum_append,sum_append]
    exact Rat.le_trans ((Rat.add_le_add_right).mpr a0.gain) ((Rat.add_le_add_left).mpr a1.gain)
  · intro b
    have t := a0.length b;have u0 := a1.length b
    simp only at t u0 ⊢
    rw [cap,Rat.natCast_add,rebuilt.billed,orig.billed]
    grind

theorem Better.combine (old : Division c w u v e)
    (a0 : Better P (Z.filter c) (u,restrictLabels c r) z A)
    (a1 : Better P (Z.filter (fun x => !c x)) (v,restrictLabels (fun i => !c i) r) z' B) :
    ∃ a, Weave z.1 z'.1 a e ∧ Better P Z (w,r) (a,z.2++z'.2) (A+B) := by
  obtain ⟨a,cross,ports⟩ := old.order.replace a0.exactPorts a1.exactPorts
  exact ⟨_,cross,a0.attach a1 (List.filter_append_perm ..) (receipt_left ..) old.order cross ports⟩

theorem Better.physical (v : Better P X p z A) (pos : 0<P.grid) (b : Color) :
    toll P.space b z.1 ≤ toll P.space b p.1 + A +
      (((roads p.1).length:Rat)+(slots X p:Rat))*P.grid := by
  have u := (round_limits z.1 pos b).1
  have t := (round_limits p.1 pos b).2
  have c := v.length b
  grind
end OnlineRTSP.Route
