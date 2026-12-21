import Word3.RankPlan

/-! Means for the actual summed A, B and C scores of a single shared plan. -/

namespace Word3.Rank
open Finset
variable {A T S M : Type} {p d h l h' l' k K : ℕ} [Fact p.Prime]

theorem retag_within [DecidableEq T] [DecidableEq S] (a : Finset A)
    (f : A → T) (g : A → S) (he : ∀ i j, f i = f j ↔ g i = g j) :
    within a f k = within a g k := by
  ext u
  simp only [mem_within,Together,Function.comp_apply,he]

theorem retag_aScore [DecidableEq A] [DecidableEq T] [DecidableEq S] (a : Finset A)
    (f : A → T) (g : A → S) (he : ∀ i j, f i = f j ↔ g i = g j) :
    aScore a f = aScore a g := by
  unfold aScore collisions
  simp_rw [he]

theorem retag_bScore [DecidableEq T] [DecidableEq S] (a : Finset A)
    (x : A → Dig p d) (f : A → T) (g : A → S) (he : ∀ i j, f i = f j ↔ g i = g j) :
    bScore a x f k = bScore a x g k := by
  rw [bScore,bScore,retag_within a f g he]

theorem retag_cTarget [DecidableEq T] [DecidableEq S] (a : Finset A)
    (x w : A → Dig p d) (f : A → T) (g : A → S) (he : ∀ i j, f i = f j ↔ g i = g j) :
    cTarget a x w f k = cTarget a x w g k := by
  rw [cTarget,cTarget,retag_within a f g he]

namespace Data
variable {D : Data A p d} {P : Plan p d h l} {P' : Plan p d h' l'} {r : Row p d}

theorem same_tag (he : P.Refines P' r) (x : A → Dig p d) (a b : A) :
    (P'.full ∘ x) a = (P'.full ∘ x) b ↔
      refineTag (P.full ∘ x) x r a = refineTag (P.full ∘ x) x r b := by
  simp only [Function.comp_apply,he _ _,refineTag,Prod.mk.injEq]

theorem records_next (D : Data A p d) (c : A) (he : P.Refines P' r) :
    D.records P' c = retained (D.records P c) (residual D.x D.y (D.z c)) r := by
  ext q
  simp [records,retained,he.zero,and_assoc]

variable [Fintype M] {rows : M → Row p d} {next : M → Plan p d h' l'}

theorem collision_mean [DecidableEq A] (hd : D.Valid) (hm : Balanced rows K) (hK : 1 ≤ K)
    (he : ∀ m, P.Refines (next m) (rows m)) :
    MeanBound p 1 (D.collision P) (fun m => D.collision (next m)) := by
  have ha (m : M) := retag_aScore D.left _ _ (same_tag (he m) D.x)
  have hb (m : M) := retag_aScore D.right _ _ (same_tag (he m) D.y)
  unfold collision
  simp_rw [ha,hb]
  exact (aScore_mean hm hK _ _ hd.left).add (aScore_mean hm hK _ _ hd.right)

theorem bucket_mean (D : Data A p d) (hm : Balanced rows K) (hk : 0 < k)
    (hK : k ≤ K) (he : ∀ m, P.Refines (next m) (rows m)) :
    MeanBound (p^k) p (D.bucket P k) (fun m => D.bucket (next m) k) := by
  have ha (m : M) := retag_bScore (k := k) D.left D.x _ _ (same_tag (he m) D.x)
  have hb (m : M) := retag_bScore (k := k) D.right D.y _ _ (same_tag (he m) D.y)
  have hc (m : M) := retag_bScore (k := k) D.target D.z _ _ (same_tag (he m) D.z)
  unfold bucket
  simp_rw [ha,hb,hc]
  exact ((bScore_mean hm hk hK _ _ _).add (bScore_mean hm hk hK _ _ _)).add
    (bScore_mean hm hk hK _ _ _)

theorem cert_mean_high (D : Data A p d) (P : Plan p d h l)
    (hm : Balanced rows K) (hk : 0 < k) (hK : 2*k ≤ K) :
    MeanBound (p^(2*k)) p (D.cert P k) (fun m => D.cert (P.highStep (rows m)) k) := by
  unfold cert
  apply MeanBound.sum D.target _ (fun c m =>
    cTarget (D.records (P.highStep (rows m)) c) (first D.x) (residual D.x D.y (D.z c))
    ((P.highStep (rows m)).high ∘ first D.x) k)
  intro c _
  have hc (m : M) :
      cTarget (D.records (P.highStep (rows m)) c) (first D.x) (residual D.x D.y (D.z c))
        ((P.highStep (rows m)).high ∘ first D.x) k =
      cTarget (retained (D.records P c) (residual D.x D.y (D.z c)) (rows m)) (first D.x)
        (residual D.x D.y (D.z c)) (refineTag (P.high ∘ first D.x) (first D.x) (rows m)) k := by
    rw [D.records_next c (P.highStep_refines _)]
    apply retag_cTarget
    intro i j
    simp [Plan.highStep,Plan.prepend_eq,refineTag]
  simp_rw [hc]
  exact cTarget_mean_high hm hk hK _ _ _ _

theorem cert_mean_low (D : Data A p d) (P : Plan p d h l)
    (hm : Balanced rows K) (hK : k ≤ K) :
    MeanBound (p^k) 1 (D.cert P k) (fun m => D.cert (P.lowStep (rows m)) k) := by
  unfold cert
  apply MeanBound.sum D.target _ (fun c m =>
    cTarget (D.records (P.lowStep (rows m)) c) (first D.x) (residual D.x D.y (D.z c))
    ((P.lowStep (rows m)).high ∘ first D.x) k)
  intro c _
  simp_rw [fun m => D.records_next c (P.lowStep_refines (rows m))]
  exact cTarget_mean_low hm hK _ _ _ _

end Data
end Word3.Rank
