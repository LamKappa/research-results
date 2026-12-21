import Word3.StreamDense
import Word3.StreamScaled

/-!
The end of the dense computation. This theorem stops at the aggregate
readout Dense.get. Extras and low-side interference have not been subtracted.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron Word3.Transform Word3.Banks Word3.Blocks

variable {H A B C D E W S X G U : Type}
    {k d R i j a b c o Y Z e N t h u v : ℕ}
    [Fintype H] [Fintype A] [Fintype B] [Fintype C] [Fintype S] [Fintype D]
    [Fintype E] [Fintype W] [Fintype X] [DecidableEq H] [DecidableEq A]
    [DecidableEq B] [DecidableEq C] [DecidableEq S] [DecidableEq D]
    [Fintype G] [DecidableEq G] [Fintype U]
    {plus : D → D → D} {merge : S → S → S} {tail : G → G → G}
    {K : Kernel D E plus} {Q : Kernel S W merge} {V : Kernel G U tail}

def blockScale (P : SquareOf H E W A C B k R) (Qm : Map Q) := Qm.scale^k * P.scale

omit [Fintype H] [Fintype A] [Fintype B] [Fintype C] [Fintype S] [Fintype E] [Fintype G]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq H] in
theorem scale_formula (P : SquareOf H E W A C B k R) (Qm : Map Q) (Vm : Map V) (d e : ℕ) :
    Dense.scale d P Qm (Vm.axes (Fin e)) = scalar (blockScale P Qm) Vm.scale d e := by
  simp only [Dense.scale,Map.axes,Pos,Fintype.card_prod,Fintype.card_fin,
    blockScale,scalar,Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm d k]
  ring

def resultAddress (eo : LastAxis k H C S ≃ Fin o) (eg : G ≃ Fin Y)
    (p : ℕ) (h : Pos d k → H) (z : Pos d k → C) (q : Pos d k → S) (w : Fin e → G) :=
  p + offset (coordinates eo d (perm.symm (h,z,q))) * Y^e + offset (coordinates eg e w)

theorem dense_result (P : SquareOf H E W A C B k R)
    (M : Map K) (Qm : Map Q) (Vm : Map V)
    (L : Labels k i j a b c o H A B C D E W S)
    (eg : G ≃ Fin Y) (eu : U ≃ Fin Z) (h : Y ≤ Z)
    (x : Dense.Left d k H A D (Fin e → G))
    (y : Dense.Right d k B X D (Fin e → G)) (p : X → Pos d k → S)
    (h₀ : Pos d k → H) (z : Pos d k → C) (q : Pos d k → S) (w : Fin e → G) :
    (denseCode P M Qm Vm L eg eu h).result (blockScale P Qm) Vm.scale
      (panel L.srcA eg (rawLeft x)) (panel L.srcB eg (rawRight y p))
      (coordinates L.dst d (perm.symm (h₀,z,q))) (coordinates eg e w) =
    Dense.get P M Qm (Vm.axes (Fin e)) x y p h₀ z q w := by
  rw [Pipeline.result,signal_value,panel_at,Dense.get,scale_formula]
  simp only [resultTable,Equiv.apply_symm_apply]

theorem dense_get_run {dev : Device} {m : Store} {ports : Locations}
    (P : SquareOf H E W A C B k R)
    (M : Map K) (Qm : Map Q) (Vm : Map V)
    (L : Labels k i j a b c o H A B C D E W S)
    (eg : G ≃ Fin Y) (eu : U ≃ Fin Z) (hYZ : Y ≤ Z)
    (x : Dense.Left d k H A D (Fin e → G))
    (y : Dense.Right d k B X D (Fin e → G)) (p : X → Pos d k → S)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hR : 1 < R) (hZ : 1 < Z)
    (hi : 0 < i) (hj : 0 < j) (ho : 0 < o) (hY : 0 < Y)
    (hN : 2 ≤ N) (hr : R^d ≤ N^t) (hz : Z^e ≤ N^h)
    (hl : Room dev.words i j a b c o R d Y Z e ports) (hsw : dev.words ≤ dev.limit)
    (hw : N^(denseCode P M Qm Vm L eg eu hYZ).finishedWidth
      (blockScale P Qm) Vm.scale t h u v ≤ dev.limit)
    (hm : Headers ports i j a b c o R d Y Z e m) (hfit : Fits dev.limit m)
    (hx : Slab m ports.left (numbered (panel L.srcA eg (rawLeft x))))
    (hy : Slab m ports.right (numbered (panel L.srcB eg (rawRight y p))))
    (hX : ∀ k w, (rawLeft x k w).natAbs ≤ N^u)
    (hV : ∀ k w, (rawRight y p k w).natAbs ≤ N^v) :
    let T := denseCode P M Qm Vm L eg eu hYZ
    let code := T.finish (blockScale P Qm) Vm.scale
    code.size ≤ dev.limit ∧
    ∃ n, Run dev.input dev.length dev.words dev.limit code m n (T.finishedTicks d e) ∧
      Fits dev.limit n ∧
      T.finishedTicks d e ≤ fullFactor a b c R Z * ((d+e+1)*(Z^e*R^d)) ∧
      Headers ports i j a b c o R d Y Z e n ∧ FullGuard ports R d o Y Z e m n ∧
      ∀ h₀ z q w, n (resultAddress L.dst eg ports.result h₀ z q w) =
        Dense.get P M Qm (Vm.axes (Fin e)) x y p h₀ z q w := by
  let T := denseCode P M Qm Vm L eg eu hYZ
  have hp : 0 < blockScale P Qm := Nat.mul_pos (Nat.pow_pos Qm.pos) P.pos
  have hx' : ∀ k', Bounded (panel L.srcA eg (rawLeft x) k') (N^u) :=
    fun _ _ => hX _ _
  have hy' : ∀ k', Bounded (panel L.srcB eg (rawRight y p) k') (N^v) :=
    fun _ _ => hV _ _
  obtain ⟨hcode,n,hrun,hsafe,ht,hout,hhead,hguard⟩ :=
    finish_run (I := dev.input) (l := dev.length) T ha hb hc hR hZ hi hj ho hY
      hp Vm.pos hN hr hz hl hsw hw hm hfit hx hy hx' hy'
  refine ⟨hcode,n,hrun,hsafe,ht,hhead,hguard,?_⟩
  intro h₀ z q w
  have he := hout (number (coordinates L.dst d (perm.symm (h₀,z,q)))) (coordinates eg e w)
  simp only [numbered,unrank_number] at he
  exact he.trans (dense_result P M Qm Vm L eg eu hYZ x y p h₀ z q w)

end Word3.Stream
