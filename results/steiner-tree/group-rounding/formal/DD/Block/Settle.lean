import DD.Block.Pay
/-! Tree induction at a single quadrature point. Two outgoing orders at
any fork refer to the same instance, threshold, and deterministic table. -/
namespace DD.Block
open KSum Twig Tile Budget Weave Early
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
    {c : Site V} {p R L : ℝ} {n : Note}

def EntryPaid (A : World V ι) (p R : ℝ) (X : Branch V) (L : ℝ) :=
  ∀ n, Legal A p X.t X.w L n → Funded A R p X L n

def Outside (A : World V ι) (p : ℝ) (c : Site V) (L : ℝ) (n : Note) :=
  ∃ i j, Legal A p c.i c.a c.right i ∧ Legal A p c.j c.b c.left j ∧
    30*penny*c.left + 30*penny*c.right + penny*c.w ≤ unroll A p c L n i j

theorem patch (h : c.OK A)
    (l : EntryPaid A p R (leftHand c) c.right) (r : EntryPaid A p R (rightHand c) c.left)
    (s : Outside A p c L n) : Funded A R p (outer c) L n := by
  obtain ⟨i,j,u,v,e⟩ := s
  exact Funded.pair h (l i u) (r j v) e

theorem stitch (M : Nominal) (d : InBand p) (ok : Legal A p c.tree c.w L n)
    {z : V} {t : BTree V} {w : ℝ} (u : Weave.Wire A c z t w)
    (l : EntryPaid A p R (leftHand c) c.right) (r : EntryPaid A p R (rightHand c) c.left) :
    Funded A R p (outer c) L n := by
  by_cases b : Thin A p c t w n
  · have k : Normal A p c z t w n := ⟨u,b⟩
    obtain ⟨g,y⟩ := k.goes M d ok
    have eq : rightHand c = ⟨t,w⟩ := by rw [rightHand,k.shape_eq.2.1,k.shape_eq.2.2]
    rw [eq] at r
    exact Funded.more k.rung k.notZero y (r _ g)
  · exact patch u.head l r (directed u d M ok b)

theorem joined (M : Nominal) (d : InBand p) (h : c.OK A)
    (l : EntryPaid A p R (leftHand c) c.right) (r : EntryPaid A p R (rightHand c) c.left)
    (ok : Legal A p c.tree c.w L n) : Funded A R p (outer c) L n := by
  by_cases i : Inner c.i
  · by_cases j : Inner c.j
    · exact patch h l r (parallel ⟨h,i,j⟩ d M ok)
    obtain ⟨v,g⟩ := Late.direct (mt (Late.inner_iff _).mp j)
    exact stitch M d ok (t:=c.i) (w:=c.a) (z:=v) ⟨h,.inr ⟨g,rfl,rfl⟩,i⟩ l r
  obtain ⟨v,g⟩ := Late.direct (mt (Late.inner_iff _).mp i)
  by_cases j : Inner c.j
  · exact stitch M d ok (t:=c.j) (w:=c.b) (z:=v) ⟨h,.inl ⟨g,rfl,rfl⟩,j⟩ l r
  obtain ⟨w,k⟩ := Late.direct (mt (Late.inner_iff _).mp j)
  exact end_pair h d ok g k R

theorem plain_tree (M : Nominal) (d : InBand p) (R : ℝ) (t : BTree V) (h : A.Region t)
    (w L : ℝ) (w0 : 0 ≤ w) : EntryPaid A p R ⟨t,w⟩ L := by
  induction t generalizing w L with
  | tip i => exact fun n _ => tip A R p i w L n w0
  | fork v i a j b l r =>
    let c := Site.mk v i a j b w
    intro n ok
    exact joined M d (show c.OK A from ⟨h,w0⟩)
      (l h.left a c.right h.legal.2.1) (r h.right b c.left h.legal.2.2.2) ok
end
end DD.Block
