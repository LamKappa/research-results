import Candidate.ScanPrecision
namespace OnlineRTSP.Bit
open Stack Geo Network
variable {A B : Type}

theorem transferred_min (c : A → Rat) (f : A → B) (v : A) (l : List A) :
    let img := fun u => (c u,f u)
    cheapest Prod.fst (img v) (l.map img) = img (cheapest c v l) := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,cheapest]
    split <;> apply ih

theorem least_map (c : A → Rat) (f : A → B) (v : A) (l : List A) :
    let img := fun u => (c u,f u)
    least Prod.fst (img v) (l.map img)=img (least c v l) := by
  let img := fun u => (c u,f u)
  have h : (l.map img).headD (img v)=img (l.headD v) := by cases l <;> rfl
  change least Prod.fst (img v) (l.map img)=_
  rw [least,h]
  exact transferred_min ..

variable {I : Type} {n : I → Nat} {s : I → Expr} {X Y : I → Type}
   [∀ i, Codec (Y i)] {l : ∀ i, List (X i)} {f : ∀ i, X i → Y i}

def Shown (n : I → Nat) (s : I → Expr) (l : ∀ i, List (X i)) (f : ∀ i, X i → Y i) :=
  Calc n s (fun i => (l i).map (f i))

theorem Shown.items (h : Shown n s l f) : Calc n s (fun i => (l i).map (f i)) := h
theorem Shown.display (h : Shown n s l f) :
    Display n s l (fun i v => encode (f i v)) := by
  apply h.items.asDisplay.values.same
  intro i;rw [List.map_map];rfl

theorem asShown (h : Display n s l (fun i v => encode (f i v))) :
    Shown n s l f := by
  apply Display.calc
  apply h.values.same
  intro i;rw [List.map_map];rfl

theorem Shown.whereTrue (h : Shown n s l f) (p : ∀ i, X i → Bool)
    (test : ∀ {z : Visit l → Expr}, Calc (fun j => n j.i) z (fun j => f j.i j.a) →
      Ready (fun j => n j.i) z (fun j => s j.i) → Ready (fun j => n j.i) z (fun j => p j.i j.a)) :
    Shown n s (fun i => (l i).filter (p i)) f :=
  asShown (h.display.select p (fun a ctx => test a ctx))

theorem Shown.transform {Z : I → Type} [∀ i, Codec (Z i)] (h : Shown n s l f)
    (g : ∀ i, X i → Z i)
    (work : ∀ {z : Visit l → Expr}, Calc (fun j => n j.i) z (fun j => f j.i j.a) →
      Ready (fun j => n j.i) z (fun j => s j.i) → Calc (fun j => n j.i) z (fun j => g j.i j.a)) :
    Shown n s l g :=
  asShown (h.display.transform (fun i x => encode (g i x)) (fun a ctx => work a ctx))

theorem Shown.getMin (h : Shown n s l f) (c : ∀ i, X i → Rat)
    {v : ∀ i, X i} (fallback : Calc n s (fun i => f i (v i)))
    (base : Ready n s (fun i => c i (v i)))
    (test : ∀ {z : Visit l → Expr}, Calc (fun j => n j.i) z (fun j => f j.i j.a) →
      Ready (fun j => n j.i) z (fun j => s j.i) → Ready (fun j => n j.i) z (fun j => c j.i j.a)) :
    Calc n s (fun i => f i (least (c i) (v i) (l i))) := by
  have nodes := (h.transform (fun i a => (c i a, f i a)) (fun t x => (test t x).calc.pair t)).items
  have first := nodes.headD (base.calc.pair fallback)
  have price : Apply n s (fun i => (Prod.fst : (Rat × Y i) → Rat)) :=
    fun ⦃_ _⦄ _ _ _ x => x.fst
  exact (nodes.cheapest first price).snd.same (fun i => congrArg Prod.snd (least_map (c i) (f i) (v i) (l i)))

theorem Shown.cart {Y' X' : I → Type} [∀ i, Codec (Y' i)] {v : ∀ i, List (X' i)}
    {g : ∀ i, X' i → Y' i} (h : Shown n s l f) (u : Shown n s v g) :
    Shown n s (fun i => Geo.cart (l i) (v i)) (fun i t => (f i t.1,g i t.2)) := by
  apply (h.items.cart u.items).same
  intro i;simp only [Geo.cart,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]

end OnlineRTSP.Bit
