import RP.Tempo.Select
import RP.Receipt.NoMoney
namespace Tempo
open Rates

variable {I : Type} {m : Scale} {x : I → Word}
    {s u v f : I → ℚ}

theorem Ready.mix (hu : Ready m x u) (a b : ℚ) :
    Ready m x (fun i => Relay.mix (u i) a b) :=
  (((Ready.fixed m x 1).subRat hu).mul (Ready.fixed _ _ a)).add (hu.mul (Ready.fixed _ _ b))

theorem Ready.piece (hu : Ready m x u) (a : ℚ) (t : Segment) :
    Ready m x (fun i => (t.pick a (u i)).v) :=
  ((hu.subRat (Ready.fixed m x a)).div (Ready.fixed _ _ (t.right-a))).mix t.lo.v t.hi.v

theorem Ready.seek (hu : Ready m x u) (a : ℚ) (l : List Segment) :
    Ready m x (fun i => (Rates.seek (u i) a l).2.v) := by
  induction l generalizing a with
  | nil => exact Ready.fixed m x (0:ℚ)
  | cons t l ih =>
    have hp := hu.ratLe (Ready.fixed _ _ t.right)
    exact (hp.ite (hu.piece a t) (ih t.right)).change fun i => by
      rw [Rates.seek]
      split <;> rfl

theorem Ready.query (hs : Ready m x s) (hf : Ready m x f) (hu : Ready m x u) (t : Tree) :
    Ready m x (fun i => (Tree.lookup (s i) (f i) (u i) t).2.v) := by
  induction t with
  | leaf l => exact hu.seek 0 l
  | price a l r hl hr =>
    exact ((hs.ratLe (Ready.fixed _ _ a)).ite hl hr).change fun i => by
      rw [Tree.lookup];split <;> rfl
  | level a l r hl hr =>
    exact ((hf.ratLe (Ready.fixed _ _ a)).ite hl hr).change fun i => by
      rw [Tree.lookup];split <;> rfl

theorem Ready.offer (hs : Ready m x s) : Ready m x (fun i => Rates.offer (s i)) :=
  (Ready.fixed m x Rates.p).ratMin ((Ready.fixed m x 0).ratMax
    ((hs.subRat (Ready.fixed _ _ (605/1000))).div (Ready.fixed _ _ (472/1000))))

theorem Ready.discount (hs : Ready m x s) : Ready m x (fun i => Rates.u (s i)) :=
  (Ready.fixed m x Rates.p).ratMin ((Ready.fixed m x 0).ratMax
    ((hs.subRat (Ready.fixed _ _ (634/1000))).div (Ready.fixed _ _ (417/1000))))

theorem Ready.decay (hu : Ready m x u) : Ready m x (fun i => Rates.decay (u i)) :=
  (Ready.fixed m x 1).ratMin (((Ready.fixed m x 2).div hu).subRat (Ready.fixed _ _ 1))

theorem reply_eq (s u v : ℚ) (st : Rates.State) :
    (reply s u v st).v=(Rates.find s u v st).2.v := by
  rw [reply,Window.cut]
  split <;> rfl

theorem Ready.reply (hs : Ready m x s) (hu : Ready m x u) (hv : Ready m x v)
    (st : Rates.State) : Ready m x (fun i => (Rates.reply (s i) (u i) (v i) st).v) := by
  have h := hv.div (hs.subRat hs.discount)
  have ht (b : Bool) := hs.query hu.decay h (Rates.index b st)
  have he := (Ready.fixed m x 1).ratLt hu
  apply (he.ite (ht true) (ht false)).change
  intro i
  rw [reply_eq,Rates.find]
  by_cases q : 1<u i
  · rw [ite_eq_left q,decide_eq_true q];rfl
  rw [ite_eq_right q,decide_eq_false q];rfl
end Tempo
