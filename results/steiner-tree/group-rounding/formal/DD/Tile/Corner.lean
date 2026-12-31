import DD.Tile.Branch
namespace DD.Tile.Signal.State
open Kind Term Page
noncomputable section

variable {s : ℕ → ℝ} {b : Geo} {a : Job} {f : Bool}
variable (h : State a b f s) (m : Twin a b)
include h m

theorem multi_live : (corner a).Live s := by
  have leg := m.toMeasured.toLegal
  have q := m.dual
  have vn := m.v0
  have un := m.u0
  have zn := m.z0
  have yu := m.ux.trans m.xy
  have z := m.zx.trans m.xy
  have uc := (sub_le_self b.u leg.W0).trans yu
  have vc := (sub_le_self b.v leg.w0).trans m.vy
  have pq := max_le vc uc
  have J := max_le leg.y0 pq
  have j := m.toMeasured.toLegal
  have qq := Geo.Legal.kuv b
  rw [corner,join_live,put_live,put_live]
  constructor
  · intro paired
    rw [join_live,put_live]
    constructor
    · simp only [join_live,cap_live,pos_live,small_live,ev_sub,h.vE,h.uE,h.yE,h.toRead.eW,
        h.toRead.ew,h.d26 q,h.d27 q,h.d28 q,h.d29 q,Job.multiple]
      have ml := le_min un vn
      have mt := le_min ml (le_max_left (0:ℝ) (max (b.v-b.w) (b.u-b.W)))
      simp only [pq,J,ml,mt,and_self]
    · intro _
      rw [join_live,cap_live,small_live,h.d30 q,h.d31 q,ev_sub,ev_sub,ev_sub,ev_add,h.v12,h.v11,
        h.zE,h.oE,h.uE,h.vE,h.kE,Job.singleExtra,ite_eq_left paired,min_comm b.u b.z,
        min_comm b.v b.z]
      have l := le_min zn un
      have r := le_min zn vn
      have p := min_le_left b.z b.u
      have t := min_le_left b.z b.v
      have diff : |min b.z b.u-min b.z b.v| =
          max (min b.z b.u-min b.z b.v) (min b.z b.v-min b.z b.u) := by
        rcases le_total (min b.z b.u) (min b.z b.v) with e|e
        · rw [abs_of_nonpos (by linarith),max_eq_right (by linarith),neg_sub]
        · rw [abs_of_nonneg (by linarith),max_eq_left (by linarith)]
      exact ⟨⟨diff,abs_le.mpr ⟨by linarith,by linarith⟩⟩,rfl,le_min j.o0 (sub_nonneg.mpr qq)⟩
  · intro e
    have no : ¬paired a := by
      intro le
      have u := (Bool.and_eq_true _ _).mp le
      have v := (Bool.and_eq_true _ _).mp e
      simpa only [Role.adjacent,u.1,u.2,bne_self_eq_false,Bool.false_eq_true] using v.2
    rw [pos_live,h.d30 q,h.zE,Job.singleExtra,ite_eq_right no]
    split
    · rw [ev_sub,h.v12,h.vE]
      exact ⟨rfl,max_le zn ((sub_le_self _ vn).trans (min_le_left ..))⟩
    · rw [ev_sub,h.v11,h.uE]
      exact ⟨rfl,max_le zn ((sub_le_self _ un).trans (min_le_left ..))⟩

theorem clip_live : (clipped a).Live s := by
  have leg := m.toMeasured.toLegal
  have w1 : b.w ≤ b.y := by unfold Geo.w;linarith [m.xy,leg.y0,m.u0]
  have w2 : b.W ≤ b.y := by unfold Geo.W;linarith [leg.y0,m.v0]
  have d := max_le w1 w2
  have hn := leg.w0.trans (le_max_left b.w b.W)
  have z := max_le leg.x0 (sub_le_self b.x hn)
  have q := le_min leg.o0 (le_max_left (0:ℝ) (b.x-max b.w b.W))
  rw [clipped,put_live];intro _
  simp only [join_live,cap_live,pos_live,small_live,h.d32 m.dual,h.d33 m.dual,h.d34 m.dual,
    ev_sub,h.toRead.ew,h.toRead.eW,h.yE,h.xE,h.oE,Job.clip,d,z,q,and_self]

theorem targets : eval s (target a) = a.tgt b ∧ eval s (tag a) = 2*Job.clip b - a.tgt b := by
  have q : eval s (target a) = a.tgt b := by
    simp only [target,Job.tgt,eval_ite,h.vE,h.uE]
  exact ⟨q,by rw [tag,ev_sub,ev_scale,h.d34 m.dual,q,Rat.cast_ofNat]⟩

theorem transfer_live : (transfers a).Live s := by
  rw [transfers,join_live,join_live,put_live,put_live,put_live]
  have j := m.toMeasured.toLegal
  have u := m.dual
  refine ⟨⟨fun _ => ?_,fun _ => ?_⟩,fun t => ?_⟩
  · split <;> rename_i hi
    · rw [join_live,pos_live,small_live,h.d35 u,h.d36 u,Job.moveC,ite_eq_left hi,ite_eq_left hi,
        ev_sub,h.toRead.eW,h.toRead.eH,h.uE]
      exact ⟨⟨rfl,max_le m.u0 (sub_le_self _ j.W0)⟩,rfl,le_min j.H0 (le_max_left ..)⟩
    · rw [join_live,pos_live,small_live,h.d35 u,h.d36 u,Job.moveC,ite_eq_right hi,ite_eq_right hi,
        ev_sub,h.toRead.ew,h.toRead.eG,h.vE]
      exact ⟨⟨rfl,max_le m.v0 (sub_le_self _ j.w0)⟩,rfl,le_min j.G0 (le_max_left ..)⟩
  · rw [join_live,pos_live,small_live,h.d37 u,h.d38 u,ev_sub,h.xE,ev_scale,h.toRead.er,
       highStop,eval_ite,h.toRead.ew,h.toRead.eW]
    have wk : 0 ≤ (if a.way == 1 then b.W else b.w) := by split;exact j.W0;exact j.w0
    push_cast
    exact ⟨⟨rfl,max_le j.x0 (sub_le_self _ wk)⟩,rfl,le_min (mul_nonneg (by norm_num) j.r0)
      (le_max_left ..)⟩
  · simp only [facts_live,List.forall_mem_cons,List.not_mem_nil,false_implies,eval_ite,ev_neg,
      (h.targets m).2]
    have p := m.tag t
    split at p <;> rename_i k
    · rw [ite_eq_left k];exact ⟨by linarith,fun _ => True.intro⟩
    · rw [ite_eq_right k];exact ⟨by linarith,fun _ => True.intro⟩
end
end DD.Tile.Signal.State
