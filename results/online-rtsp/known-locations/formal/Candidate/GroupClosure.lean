import Candidate.GroupGraph
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}
variable {x y o : V} {K : Rat} {l : List V}


theorem depot_restrict (d : Space V) (se : List (Ball V)) (t : Stage V) (o : V)
    (a : Ball V) :
    restrictTo d se t o a o=center d se t o a := by
  rw [restrictTo,center];split <;> rfl

def rent (d : Space V) (se : List (Ball V)) (t : Stage V) (o : V) (x : V) (a : Ball V) :=
  d.d (center d se t o a) (restrictTo d se t o a x)

theorem rent_root (d : Space V) (se : List (Ball V)) (t : Stage V) (o : V) (a : Ball V) :
    rent d se t o o a=0 := by rw [rent,depot_restrict,d.diag]

theorem Geometry.rent (h : Geometry d pool o se s t K) (mx : x ∈ pool)
    (a : Ball V) : Geo.rent d se t o x a ≤ Geo.diameter d (cell d pool se t a) := by
  rw [Geo.rent,restrictTo];split
  · rename_i own
    have hit := h.assembly.coarse.ok.label own
    exact diameter_bound d (contact_iff.mp (h.assembly.center hit)).1 (cell_iff.mpr ⟨mx,own⟩)
  · rw [d.diag];exact diameter_nonneg ..

def internalUse (d : Space V) (se : List (Ball V)) (s t : Stage V) (o : V) (g : Graph V)
    (a : Ball V) :=
  sumOn (g.flatMap (innerEdge d se s t o a)) (fare d)

theorem Geometry.inner_walk (h : Geometry d pool o se s t K) {targets : List V}
    (mx : x ∈ pool) (sub : l ⊆ pool) (endAt : endpoint x l=o)
    (root : center d se t o a ∈ targets)
    (keep : ∀ y ∈ targets, y=center d se t o a ∨ y ∈ cell d pool se t a ∧ y ∈ x::l) :
    ∃ path, endpoint (center d se t o a) path=center d se t o a ∧
      targets ⊆ center d se t o a::path ∧
      length d (center d se t o a) path ≤
        Geo.rent d se t o x a+internalUse d se s t o (moves x l) a+2*linkPrice d pool se s t o a := by
  let p := center d se t o a
  let f := restrictTo d se t o a
  let g := (moves x l).flatMap (innerEdge d se s t o a)
  let z := (p,f x)::g
  let k := links d pool se s t o a
  have e := h.inner a (moves_local mx sub)
  have par (c : V → Bool) (u : ConstantOn c k) : flips c z=false := by
    have r : flips c g=(c (f x) ^^ c p) := by
      have b := e.path c u
      rw [endAt,depot_restrict] at b;exact b
    rw [flips_at,r]
    exact (show ∀ a b : Bool, ((a ^^ b) ^^ (b ^^ a))=false by decide) _ _
  have conn (c : V → Bool) (u : ConstantOn c k) (b : ConstantOn c z) :
      ∀ y ∈ targets, c y=c p := by
    have flat : ConstantOn c g := fun _ m => b _ (.tail _ m)
    have head : c p=c (f x) := b _ (.head _)
    intro y m
    rcases keep y m with rfl|⟨j,t0⟩
    · rfl
    · have hit := e.constant c u flat y t0
      have eq : f y=y := by rw [show f y=restrictTo d se t o a y by rfl,
        restrictTo,ite_eq_left (cell_iff.mp j).2]
      rw [←eq];exact hit.trans head.symm
  obtain ⟨line,finish,order,cost⟩ := lifted_walk d (g:=z) (k:=k) root par conn
  refine ⟨line,finish,order,?_⟩
  have eq : sumOn z (fare d)=Geo.rent d se t o x a+internalUse d se s t o (moves x l) a := by
    unfold z Geo.rent internalUse
    rfl
  have size : sumOn k (fare d)=linkPrice d pool se s t o a := rfl
  rw [eq,size] at cost
  exact cost

theorem Geometry.inner_price (h : Geometry d pool o se s t K) {targets : List V}
    (full : ∀ v, v ∈ pool) (nd : targets.Nodup)
    (mx : x ∈ pool) (sub : l ⊆ pool) (endAt : endpoint x l=o)
    (root : center d se t o a ∈ targets)
    (keep : ∀ y ∈ targets, y=center d se t o a ∨ y ∈ cell d pool se t a ∧ y ∈ x::l) :
    Price.mu pool targets d ≤
      Geo.rent d se t o x a+internalUse d se s t o (moves x l) a+2*linkPrice d pool se s t o a := by
  obtain ⟨path,k,u,price⟩ := h.inner_walk mx sub endAt root keep
  exact Rat.le_trans (Price.below_walk full d nd root k u) price

end OnlineRTSP.Geo
