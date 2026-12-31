import RP.SF167.RouteFind
namespace R67.Parcel.Dispatch
noncomputable section
open Finset
open scoped Classical
variable {V E D I : Type} [QCode V] [QCode I] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}
variable [Fintype E]
variable {Γ : Type} {d : Device V I Γ} {step : Γ → Action g a}
    {l o r' : List Γ} {j j' : Γ} {fuel : ℕ}


variable [Fintype Γ] [QCode Γ] [DecidableEq Γ]

def routeBy (d : Device V I Γ) (u : I → ℚ) (b : ℚ) (step : Γ → Action g a) (m f : ℕ) :
    Router g a :=
  let matrix := Net.Band.Desk.square univ.serial [] (result d m f)
  fun x y =>
    let l := matrix x y
    guard x y (d.fee l+4*b) (unfoldRoute d u b step f x l)

omit [QCode I] in
theorem routeBy_ok (hb : Book g a L S u h b t m d) (he : Works g a L u h d κ n step)
    (hf : 1 ≤ f)
    (hc : ∀ x y, g.walk univ x y → ∃ j, d.src j = x ∧ d.dst j = y) :
    Delivers g a (L ∪ S) u (4*b) (d.table m f) (κ+n*f) (routeBy d u b step m f) := by
  refine ⟨hb.desk hf hc,?_⟩
  intro x y hw
  obtain ⟨hv,hq⟩ := found m hf (hc _ _ hw)
  have hr := (cap_call hb he hv).guarded (mul_nonneg (by norm_num) hb.pos) hw
  rw [routeBy,Net.Band.Desk.square_eq (by simp)]
  rw [← hq]
  exact hr

def higher (S : Finset I) (q : V → V → ℚ) (u tax : I → ℚ)
    (h b : ℚ) (r n m f : ℕ) (rt : Router g a) : Router g a :=
  routeBy (device (pieces g a S q h b r n) u tax) u b (assigned q h b n rt) m f

theorem higher_ok {rt : Router g a} (hd : Delivers g a L u h q κ rt) (hs : Disjoint L S)
    (hb : 0 ≤ b) (hh : h ≤ 2*b) (ht : 0 ≤ t) (htax : ∀ i ∈ S, t ≤ tax i)
    (hm : 2*b ≤ (m:ℚ)*t) (hn : 1 ≤ n) (hf : 1 ≤ f)
    (hp : ∀ j ∈ pieces g a S q h b r n, ¬Bucket.negative u j) :
    Delivers g a (L ∪ S) u (4*b) (scan g a S q u tax h b r n m f) (κ+n*f)
      (higher S q u tax h b r n m f rt) := by
  have h1 := Bucket.nonnegative_board hd.desk hs tax hb hh ht htax hm r n hp
  have h2 := works_ok hd hs (fun i hi => ht.trans (htax i hi)) b r n
  apply routeBy_ok h1 h2 hf
  intro x y hx
  obtain ⟨z,_,he⟩ := ordinary_in (S:=S) (q:=q) (a:=a) (h:=h) (b:=b) r hn hx
  exact ⟨⟨(x,y,∅,z),he⟩,rfl,rfl⟩
end
end R67.Parcel.Dispatch
