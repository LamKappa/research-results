import RP.SF167.TakeOrder
namespace R67.Parcel
open Finset Port
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [DecidableEq E] {g : Net V E D} {P F : Finset E} {h : History E}
  {A : Finset D} {H S T B L : Finset (Mask D)} {i j : Mask D} {d : D}
  {f : Mask D → Pouch D} {n t : ℕ} {u v : Prices D} {r : ℚ}

open Sweep
open Tickets (Page)
variable [QCode V] [QCode D] [Fintype E]
  {m : Setup} {s : Prices D} {hp : (g.labels P h).Nonempty} {x : Bid E D} {τ : ℚ}
  {j₀ : ℕ} {z : Page (Mask D) D} {b : ListOf D}

def options (g : Net V E D) (P : Finset E) (h : History E) (b : ListOf D) :=
  [b,b.primary g P h]

def search (g : Net V E D) (P : Finset E) (h : History E) (m : Setup)
    (d : D) (u : Prices D) :=
  (List.range visits).findSome? fun j =>
    (sheets g P h (indexAt j)).findSome? fun z =>
      (options g P h (realList g P h j d z)).findSome? fun b =>
        tryList g P h m b u

def winners (g : Net V E D) (P : Finset E) (h : History E) (m : Setup)
    (d : D) (s : Prices D) (τ : ℚ) :=
  (search g P h m d (prizes g P h s τ)).map (acceptedSale g P h s τ)

omit [QCode V] in
theorem allowed (hh : g.Progress P g.cost h) (hj : j₀ < visits)
    (hz : z ∈ sheets g P h (indexAt j₀))
    (hb : b ∈ options g P h (realList g P h j₀ d z)) (m : Setup) :
    Law g P h b ∧ b.near g P h m.C.lamp.M := by
  obtain ⟨h1,h2,_⟩ := actual_list hh hj d hz
  have ha := h2.mono (m.outer hj)
  simp only [options,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl
  · exact ⟨h1,ha⟩
  exact ⟨h1.primary hh,ha.primary⟩

theorem sales (hh : g.Progress P g.cost h) (hs : search g P h m d u=some x) :
    Sells g P h u x := by
  obtain ⟨j,hj,he⟩ := List.exists_of_findSome?_eq_some hs
  obtain ⟨z,hz,h₀⟩ := List.exists_of_findSome?_eq_some he
  obtain ⟨b,hb,h₁⟩ := List.exists_of_findSome?_eq_some h₀
  exact first_sell hh (allowed hh (List.mem_range.mp hj) hz hb m).1 h₁

theorem sells_at (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty)
    {a : Pricing.Order E D}
    (hs : winners g P h m d ((Pricing.desk g P h hp).shown s) (Pricing.desk g P h hp).tol=some a) :
    (Pricing.desk g P h hp).used s a ∧ Pricing.accepted g P h a := by
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hs
  exact collect hp (sales hh hx)

def CoversTable (g : Net V E D) (P : Finset E) (h : History E) (m : Setup)
    (b : ListOf D) (u : Prices D) :=
  Denied g P h m b u ∧ Denied g P h m (b.primary g P h) u

def Rejection (g : Net V E D) (P : Finset E) (h : History E) (m : Setup)
    (d : D) (s : Prices D) (τ : ℚ) :=
  ∀ j < visits,∀ z ∈ sheets g P h (indexAt j),
    CoversTable g P h m (realList g P h j d z) (prizes g P h s τ)

theorem failed (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty)
    (hs : Pricing.announced g P h s)
    (hx : winners g P h m d s (Pricing.desk g P h hp).tol=none) :
    Rejection g P h m d s (Pricing.desk g P h hp).tol := by
  obtain ⟨_,hu,hc⟩ := charge_ok hp s hs
  intro j hj z hz
  let b := realList g P h j d z
  have h₁ := List.findSome?_eq_none_iff.mp (Option.map_eq_none_iff.mp hx)
    j (List.mem_range.mpr hj)
  have h₂ := List.findSome?_eq_none_iff.mp (List.findSome?_eq_none_iff.mp h₁ z hz)
  have he (l) (hl : l ∈ options g P h b) :
      Denied g P h m l (prizes g P h s (Pricing.desk g P h hp).tol) :=
    no_sell (allowed hh hj hz hl m).1 (allowed hh hj hz hl m).2 hc (fun i _ => hu i)
      (h₂ _ hl)
  exact ⟨he _ List.mem_cons_self,he _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

end
end R67.Parcel
