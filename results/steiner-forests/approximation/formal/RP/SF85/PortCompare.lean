import RP.SF85.PortWitness
namespace R85.Parcel
noncomputable section
open Finset
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}
variable {P Q R : Prefix g a H} {J K : Finset I} {m n : ℕ}
variable {X Y W : Finset V}
variable [Fintype E] {q : V → V → ℚ}
open Net.Band
variable {r : ℕ} {tax : I → ℚ}


def freeStep (d : Bool) : ℕ := if d then 1 else 0
def spare (h : ℚ) (d : Bool) := if d then 2*h else 0

/-- The comparison alternates a block of direct names and at most one
intervening gap. The computation may allow additional paths. -/
inductive Layout (g : Net V E D) (a : I → Pouch D) (S : Finset I)
    (q : V → V → ℚ) (u tax : I → ℚ) (h b : ℚ) (r n : ℕ) :
    Bool → V → V → Finset I → ℚ → Prop
  | nil (d : Bool) (x : V) : Layout g a S q u tax h b r n d x x ∅ 0
  | gap {x y z : V} {A : Finset I} {c t : ℚ} (next : Access g q h x y c)
      (rest : Layout g a S q u tax h b r n false y z A t) :
      Layout g a S q u tax h b r n true x z A (c+t)
  | unit {x y z : V} {A T : Finset I} {c t : ℚ} (d : Bool)
      (next : Small g a S q h b r n x y T c) (fresh : Disjoint T A)
      (rest : Layout g a S q u tax h b r n true y z A t) :
      Layout g a S q u tax h b r n d x z (T ∪ A) (c + tagCost u tax T + t)

variable {d : Bool}
omit [Fintype V] in
theorem Layout.sub (h0 : Layout g a S q u tax h b r n d x y A c) : A ⊆ S := by
  induction h0 with
  | nil => exact empty_subset _
  | gap _ _ ih => exact ih
  | unit _ h _ _ ih => exact union_subset h.sub ih

theorem key_absent {T : Finset I} {s : List (Note I)}
    (hd : Disjoint T (allKeys s)) (d) (h : d ∈ s) : Disjoint T d.keys := by
  induction s with
  | nil => contradiction
  | cons a l ih =>
    rw [allKeys,disjoint_union_right] at hd
    rcases List.mem_cons.mp h with rfl|h'
    · exact hd.1
    · exact ih hd.2 h'

theorem spare_nn (hh : 0 ≤ h) (d : Bool) : 0 ≤ spare h d := by
  unfold spare; split <;> linarith

theorem Layout.path (hs : Layout g a S q u tax h b r n d x y A c)
    (hh : 0 ≤ h) (hpay : ∀ i ∈ S, 4*h ≤ tax i) (hn : 1 ≤ n) :
    let D := device (pieces g a S q h b r n) u tax
    ∃ l, Path D x y l ∧ allKeys (l.map D.info)=A ∧
      (l.map D.info).Pairwise (fun v w => Disjoint v.keys w.keys) ∧
      l.length ≤ 2*A.card + freeStep d ∧ D.fee l ≤ c + spare h d := by
  induction hs with
  | nil d x =>
    intro D
    refine ⟨[],.stay _,rfl,by simp,by simp,?_⟩
    simpa [Device.fee] using spare_nn hh d
  | @gap x y z A c t hnext _ ih =>
    intro D
    obtain ⟨l,hp,hk,hw,hl,hc⟩ := ih
    obtain ⟨a',ha',he⟩ := ordinary_in (S:=S) (a:=a) (q:=q) (h:=h) (b:=b) r hn hnext.1
    let j : ↥(pieces g a S q h b r n) := ⟨(x,y,∅,a'),he⟩
    refine ⟨j::l,.leg rfl hp,?_,?_,?_,?_⟩
    · rw [List.map_cons,allKeys,show (D.info j).keys=∅ from rfl,empty_union]; exact hk
    · rw [List.map_cons,List.pairwise_cons]
      exact ⟨fun _ _ => disjoint_empty_left _,hw⟩
    · simp only [freeStep,Bool.false_eq_true,ite_false,ite_true,List.length_cons] at hl ⊢
      omega
    · change D.fee l ≤ t + 0 at hc
      have hzero : (D.info j).price = a' := by simp [D,device,j]
      rw [Device.fee,List.map_cons,price_cons,hzero]
      change a' + D.fee l ≤ _ + 2*h
      linarith only [ha',hc,hnext.bound hh]
  | @unit x y z A T c t d hnext hd _ ih =>
    intro D
    obtain ⟨l,hp,hk,hw,hl,hc⟩ := ih
    obtain ⟨j,he,hj,he',hb⟩ := hnext.leg (u:=u) hh hpay
    change D.src j = x at he
    change D.dst j = y at hj
    change (D.info j).keys = T at he'
    change allKeys (l.map D.info) = A at hk
    refine ⟨j::l,.leg he (by rw [hj];exact hp),?_,?_,?_,?_⟩
    · rw [List.map_cons,allKeys,he',hk]
    · rw [List.map_cons,List.pairwise_cons,he']
      exact ⟨key_absent (by rwa [hk]),hw⟩
    · rw [List.length_cons,card_union_of_disjoint hd]
      have he1 : 0 < T.card := card_pos.mpr hnext.nonempty
      change l.length ≤ 2*A.card+1 at hl
      omega
    · change D.fee l ≤ t + 2*h at hc
      change (D.info j).price + 2*h ≤ _ at hb
      rw [Device.fee,List.map_cons,price_cons]
      change (D.info j).price + D.fee l ≤ _
      linarith only [hb,hc,spare_nn hh d]

end
end R85.Parcel

