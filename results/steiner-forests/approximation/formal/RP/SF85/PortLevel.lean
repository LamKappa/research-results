import RP.SF85.PortList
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

variable {J₁ : Type} [Fintype J₁] {d : Device V I J₁} {l : List J₁}

def Device.table (d : Device V I J₁) (m n : ℕ) (x y : V) :=
  ∑ r ∈ d.routes m n x y (fun _ => none), d.fee r

omit [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem table_eq (hr : l ∈ d.routes m n x y (fun _ => none)) :
    d.table m n x y = d.fee l := by
  apply sum_eq_single_of_mem _ hr
  exact fun r h hne => False.elim
    (hne (card_le_one.mp (d.routes_one _ _ _ _) _ h _ hr))

omit [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem table_le (m : ℕ) (h : Path d x y l)
    (hd : (l.map d.info).Pairwise fun a b => Disjoint a.keys b.keys)
    (hl : l.length ≤ n) : d.table m n x y ≤ d.fee l := by
  obtain ⟨r,hr,he⟩ := Device.any_clean m h hd hl
  exact (table_eq hr).trans_le he

theorem Book.desk (hw : Book g a L S u h b t m d) (hn : 1 ≤ n)
    (step : ∀ x y, g.walk univ x y → ∃ j, d.src j = x ∧ d.dst j = y) :
    Desk g a u (L ∪ S) (4*b) (d.table m n) := by
  have hex (x y : V) (h : g.walk univ x y) :
      (d.routes m n x y (fun _ => none)).Nonempty := by
    obtain ⟨j,hx,hy⟩ := step x y h
    have hp : Path d x y [j] := .leg hx (by rw [hy]; exact .stay _)
    obtain ⟨r,hr,_⟩ := Device.any_clean m hp (by simp) hn
    exact ⟨r,hr⟩
  refine ⟨mul_nonneg (by norm_num) hw.pos,?_,?_⟩
  · intro x y h
    obtain ⟨r,hr⟩ := hex x y h
    rw [table_eq hr]
    exact hw.cost_nn _
  · intro H x y h
    obtain ⟨r,hr⟩ := hex x y h
    rw [table_eq hr]
    exact hw.charged hr H

def scan (g : Net V E D) (a : I → Pouch D) (S : Finset I) (q : V → V → ℚ)
    (u tax : I → ℚ) (h b : ℚ) (r n m f : ℕ) :=
  (device (pieces g a S q h b r n) u tax).table m f

/-- Build a complete next-band price table. If a negative primitive
occurs the witness is a standalone order on actual original names. -/
theorem next_level (hd : Desk g a u L h q) (hsep : Disjoint L S)
    (hb : 0 ≤ b) (hh : h ≤ 2*b) (ht : 0 ≤ t) (htax : ∀ i ∈ S, t ≤ tax i)
    (hm : 2*b ≤ (m:ℚ)*t) (r : ℕ) (hn : 1 ≤ n) {f : ℕ} (hf : 1 ≤ f) :
    Standalone g a (L ∪ S) u ∨
      Desk g a u (L ∪ S) (4*b) (scan g a S q u tax h b r n m f) := by
  rcases make_book hd hsep hb hh ht htax hm r n with done|book
  · exact .inl done
  right
  apply book.desk hf
  intro x y hx
  obtain ⟨z,_,he⟩ := ordinary_in (S:=S) (q:=q) (a:=a) (h:=h) (b:=b) r hn hx
  exact ⟨⟨(x,y,∅,z),he⟩,rfl,rfl⟩

end
end R85.Parcel

