import RealT4.Edges

noncomputable section
namespace RealT4.AP
open RealT4.Machine

abbrev Shape := Size × Limits × ℝ
abbrev Raw := List Query × List Right × List Left
abbrev GroupIn := Shape × Raw
abbrev Step := GroupIn × RealTree

def putLayer {X : Type} [Fmt X] (data : Gate Raw (List X)) (g : Gate (Limits × X) Edge) :
    Code Step RealTree :=
  .seq (.bind (.seq (.gate (.snd L)) (.gate data))
    (.gate (.pair (.pair (.pair (.fst (.fst (.fst (.fst L))))
        (.sub (.snd (.snd (.fst (.fst L)))) (.snd (.snd (.fst (.fst L))))))
      (.pair (.pair (.fst (.snd (.fst (.fst L))))
        (.pair (.fst (.fst (.fst (.fst L))))
          (.sub (.snd (.snd (.fst (.fst L)))) (.snd (.snd (.fst (.fst L)))))))
        (.snd L))) R))) (scatter g)

def layerCost (h m : ℕ) := 120 + scatterCost h m

theorem layer_runs {M h : ℕ} (c : Spec M h) (k l : ℕ) (t : RealTree)
    (V : ℕ → ℝ) (δ : ℝ) (dims : Limits)
    {X : Type} [Fmt X] (data : Gate Raw (List X)) (raw : Raw) (xs : List X)
    (hd : data.val raw = xs) (hsd : data.safe M raw) (hds : data.size ≤ 10)
    (g : Gate (Limits × X) Edge) (e : X → Edge) (ok : EdgesValid M xs e)
    (hg : ∀ x ∈ xs, g.val (dims,x) = e x) (hs : ∀ x ∈ xs, g.safe M (dims,x))
    (ht : g.size ≤ 70) (hr : ∀ x ∈ xs, Machine.Tree.fetch h (e x).1 t 0 = V (e x).1) :
    Runs M (putLayer data g) ((((h,k,l),dims,δ),raw),t) (table h V e xs)
      (layerCost h xs.length) := by
  apply Runs.seq (y:=(((h,0),((dims,(h,0)),t)),xs)) (a:=119) (b:=scatterCost h xs.length)
  · apply Runs.bind (y:=xs) (a:=15) (b:=100)
    · exact .seq (.gate rfl (by simp [Gate.safe]) (by simp [Gate.size] : _ ≤ 4))
        (.gate hd hsd hds) (by omega)
    · exact .gate (by simp [Gate.val]) (by simp [Gate.safe]) (by simp [Gate.size])
    · omega
  · exact scatter_runs c t V g dims xs e ok hg hs ht hr
  · unfold layerCost; omega

def byColumn : Code Step RealTree := putLayer L qGate
def byKey : Code Step RealTree := putLayer (.fst R) yGate
def byPower : Code Step RealTree := putLayer (.snd R) xGate

variable {M h A D K b W : ℕ} {X : List Left} {Y : List Right} {Q : List Query}

def instanceIn (h k A D K : ℕ) (δ : ℝ) (Q : List Query) (Y : List Right) (X : List Left) :
    GroupIn := (((h,k,2*A*D*K),(D,K),δ),Q,Y,X)

theorem Ready.cols_runs (s : Ready M h A D K b W X Y Q) (k : ℕ) (δ : ℝ) :
    Runs M byColumn
      (instanceIn h k A D K δ Q Y X,steps h k δ (2*A*D*K))
      (colTab h D K k δ Q) (layerCost h Q.length) :=
  layer_runs s.toSpec k _ _ (Pows k δ) δ (D,K) L (Q,Y,X) Q rfl
    (by simp [Gate.safe]) (by decide) qGate (qEdge D K) s.q_ok (fun _ _ => rfl)
    s.q_safe (by decide) (fun _ hq => steps_at k δ (s.span.trans s.full.le) (s.q_pos hq))

theorem Ready.keys_runs (s : Ready M h A D K b W X Y Q) (k : ℕ) (δ : ℝ) :
    Runs M byKey
      (instanceIn h k A D K δ Q Y X,colTab h D K k δ Q)
      (keyTab h Y (cols D K k δ Q)) (layerCost h Y.length) :=
  layer_runs s.toSpec k _ _ _ δ (D,K) (.fst R) (Q,Y,X) Y rfl
    (by simp [Gate.safe]) (by decide) yGate yEdge s.y_ok (fun _ _ => rfl)
    (by intros; simp [yGate,Gate.safe]) (by decide)
    (fun y hy => s.col_tab k δ _ (s.y_ok.src y hy))

theorem Ready.terms_runs (s : Ready M h A D K b W X Y Q) (k : ℕ) (δ : ℝ) :
    Runs M byPower
      (instanceIn h k A D K δ Q Y X,keyTab h Y (cols D K k δ Q))
      (termTab h D K X (keys Y (cols D K k δ Q))) (layerCost h X.length) :=
  layer_runs s.toSpec k _ _ _ δ (D,K) (.snd R) (Q,Y,X) X rfl
    (by simp [Gate.safe]) (by decide) xGate (xEdge D K) s.x_ok (fun _ _ => rfl)
    s.x_safe (by decide)
    (fun x hx => s.key_tab (cols D K k δ Q) _ (s.x_ok.src x hx))

end RealT4.AP
