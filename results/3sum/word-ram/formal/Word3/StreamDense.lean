import Word3.StreamPipelineRun
import Word3.StreamBasis
import Word3.Dense

/-!
The complete integer dense signal, before the uniform final division.
The right input is grouped by the full shift key once, before applying
any transform. The proof commutes this grouping with the first tail map.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron Word3.Transform Word3.Banks Word3.Blocks

variable {H A B C D E W S X G U : Type}
    {k d R i j a b c o Y Z e : ℕ}

def panel (ea : A ≃ Fin i) (eg : G ≃ Fin Y)
    (x : (Fin d → A) → (Fin e → G) → ℤ) : Index i d → Vec Y e :=
  fun z => packVec eg (x ((coordinates ea d).symm z))

theorem panel_at (ea : A ≃ Fin i) (eg : G ≃ Fin Y)
    (x : (Fin d → A) → (Fin e → G) → ℤ) (z : Fin d → A) (v : Fin e → G) :
    panel ea eg x (coordinates ea d z) (coordinates eg e v) = x z v := by
  simp [panel,packVec_at]

variable [Fintype H] [Fintype A] [Fintype B] [Fintype C] [Fintype S] [Fintype D]
    [Fintype E] [Fintype W] [Fintype X] [DecidableEq H] [DecidableEq A]
    [DecidableEq B] [DecidableEq C] [DecidableEq S] [DecidableEq D]
    [Fintype G] [DecidableEq G] [Fintype U]
    {plus : D → D → D} {merge : S → S → S} {tail : G → G → G}
    {K : Kernel D E plus} {Q : Kernel S W merge} {V : Kernel G U tail}

def denseCode (P : SquareOf H E W A C B k R) (M : Map K) (Qm : Map Q) (Vm : Map V)
    (L : Labels k i j a b c o H A B C D E W S)
    (eg : G ≃ Fin Y) (eu : U ≃ Fin Z) (h : Y ≤ Z) : Pipeline i j a b c o R Y Z where
  front := rectSpec (includeAxis eg h) eu.toEmbedding Vm.front eg eu
  main := basis P M Qm L
  back := rectSpec eu.toEmbedding (includeAxis eg h) Vm.back eu eg

def rawLeft (x : Dense.Left d k H A D (Fin e → G))
    (r : Fin d → FirstAxis k H A D) (w : Fin e → G) :=
  x (perm r).1 (perm r).2.1 (perm r).2.2 w

def rawRight (y : Dense.Right d k B X D (Fin e → G)) (p : X → Pos d k → S)
    (r : Fin d → SecondAxis k B D S) (w : Fin e → G) :=
  ∑ l, if p l = (perm r).2.2 then y (perm r).1 l (perm r).2.1 w else 0

def tailLeft (Vm : Map V) (x : Dense.Left d k H A D (Fin e → G)) (z : Fin e → U) :
    Frequency.One d k H A D :=
  fun h a u => fwd (Vm.axes (Fin e)) (x h a u) z

def tailRight (Vm : Map V) (y : Dense.Right d k B X D (Fin e → G)) (z : Fin e → U) :
    Frequency.Two d k B X D :=
  fun b l u => fwd (Vm.axes (Fin e)) (y b l u) z

omit [Fintype H] [Fintype A] [Fintype D] [DecidableEq H] [DecidableEq A] [DecidableEq D] in
theorem tail_left (Vm : Map V) (x : Dense.Left d k H A D (Fin e → G))
    (r : Fin d → FirstAxis k H A D) (z : Fin e → U) :
    axisSum Vm.front (rawLeft x r) z = tuple (tailLeft Vm x z) r := rfl

omit [Fintype B] [Fintype D] [Fintype S] [DecidableEq B] [DecidableEq D] in
theorem tail_right (Vm : Map V) (y : Dense.Right d k B X D (Fin e → G))
    (p : X → Pos d k → S) (r : Fin d → SecondAxis k B D S) (z : Fin e → U) :
    axisSum Vm.front (rawRight y p r) z = tuple (pooled (tailRight Vm y z) p) r := by
  unfold axisSum rawRight tuple pooled tailRight fwd
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  by_cases he : p l = (perm r).2.2 <;> simp [he,Map.axes]

omit [Fintype A] [DecidableEq A] in
theorem front_entry (Vm : Map V) (ea : A ≃ Fin i) (eg : G ≃ Fin Y) (eu : U ≃ Fin Z)
    (h : Y ≤ Z) (x : (Fin d → A) → (Fin e → G) → ℤ) (f : Index Z e) (l : Index i d) :
    primeBank (rectSpec (includeAxis eg h) eu.toEmbedding Vm.front eg eu)
      (panel ea eg x) f l =
      axisSum Vm.front (x ((coordinates ea d).symm l)) ((coordinates eu e).symm f) := by
  simp only [primeBank, exchange, panel, rect_packed, packVec]

theorem basis_tail (P : SquareOf H E W A C B k R)
    (M : Map K) (Qm : Map Q) (Vm : Map V)
    (L : Labels k i j a b c o H A B C D E W S)
    (eg : G ≃ Fin Y) (eu : U ≃ Fin Z) (h : Y ≤ Z)
    (x : Dense.Left d k H A D (Fin e → G))
    (y : Dense.Right d k B X D (Fin e → G)) (p : X → Pos d k → S) (z : Index Z e) :
    let T := denseCode P M Qm Vm L eg eu h
    let f := (coordinates eu e).symm z
    T.main.value
      (primeBank T.front (panel L.srcA eg (rawLeft x)) z)
      (primeBank T.front (panel L.srcB eg (rawRight y p)) z) =
        packVec L.dst (tuple (Frequency.lower P M Qm (tailLeft Vm x f) (tailRight Vm y f) p)) := by
  let T := denseCode P M Qm Vm L eg eu h
  let f := (coordinates eu e).symm z
  have hl : primeBank T.front (panel L.srcA eg (rawLeft x)) z =
      packVec L.srcA (tuple (tailLeft Vm x f)) := by
    funext t
    exact (front_entry Vm L.srcA eg eu h (rawLeft x) z t).trans (tail_left Vm x _ _)
  have hr : primeBank T.front (panel L.srcB eg (rawRight y p)) z =
      packVec L.srcB (tuple (pooled (tailRight Vm y f) p)) := by
    funext t
    exact (front_entry Vm L.srcB eg eu h (rawRight y p) z t).trans (tail_right Vm y p _ _)
  change T.main.value _ _ = _
  rw [hl,hr]
  exact basis_value P M Qm L _ _ _

def resultTable (P : SquareOf H E W A C B k R)
    (M : Map K) (Qm : Map Q) (Vm : Map V)
    (x : Dense.Left d k H A D (Fin e → G)) (y : Dense.Right d k B X D (Fin e → G))
    (p : X → Pos d k → S) (r : Fin d → LastAxis k H C S) (w : Fin e → G) : ℤ :=
  Dense.signal P M Qm (Vm.axes (Fin e)) x y p (perm r).1 (perm r).2.1 (perm r).2.2 w

theorem signal_value (P : SquareOf H E W A C B k R)
    (M : Map K) (Qm : Map Q) (Vm : Map V)
    (L : Labels k i j a b c o H A B C D E W S)
    (eg : G ≃ Fin Y) (eu : U ≃ Fin Z) (h : Y ≤ Z)
    (x : Dense.Left d k H A D (Fin e → G))
    (y : Dense.Right d k B X D (Fin e → G)) (p : X → Pos d k → S) :
    (denseCode P M Qm Vm L eg eu h).value
      (panel L.srcA eg (rawLeft x)) (panel L.srcB eg (rawRight y p)) =
    panel L.dst eg (resultTable P M Qm Vm x y p) := by
  let T := denseCode P M Qm Vm L eg eu h
  let xs := panel L.srcA eg (rawLeft x)
  let ys := panel L.srcB eg (rawRight y p)
  funext v
  let r := (coordinates L.dst d).symm v
  let f (z : Fin e → U) := tuple (Frequency.lower P M Qm
    (tailLeft Vm x z) (tailRight Vm y z) p) r
  let vals : Vec Z e := fun z => T.main.value (numbered (primeBank T.front xs) (number z))
      (numbered (primeBank T.front ys) (number z)) v
  have he : vals = packVec eu f := by
    funext z
    simp only [vals, numbered, unrank_number]
    exact congrFun (basis_tail P M Qm Vm L eg eu h x y p z) v
  change T.back.value vals vals = packVec eg (resultTable P M Qm Vm x y p r)
  rw [he]
  exact rect_packed eu.toEmbedding (includeAxis eg h) Vm.back eu eg f

end Word3.Stream
