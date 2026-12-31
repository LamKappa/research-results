import RP.SF165.Rate.Board

/-! Exact monetary tests, in units of one unscaled exposure. The three
promises are K, D, N, for known, early and unknown respectively. -/
namespace R65.Rate
open Cfg

inductive Col | single | via | other | wide
  deriving DecidableEq
def columns := [Col.single,.via,.other,.wide]

def earlyBase (g : Signal) (P : Board) (A : Body) : Col → ℚ
  | .single => (r-P.s)*A.v-g.hazard-A.D
  | .via => w-P.s*A.v-A.D
  | .other => w-P.s*A.v+2*(o-t)-A.D
  | .wide => w+C-P.s*A.v-A.D

def ordinaryOffer (P : Board) : Col → ℚ
  | .single => P.one
  | .via => P.two
  | .other => P.one
  | .wide => 0

def flexibleOffer (s : ℚ) (mode : Fin 3) : Col → ℚ
  | .single => if mode = 0 then s else 1
  | .via => if mode = 0 then s else 2
  | .other => if mode = 0 then s else if mode = 1 then 2 else 1
  | .wide => if mode = 0 then s else 0

def earlyG (s f : ℚ) (second : Bool) : Col → ℚ
  | .single => if second then 0 else s-f-1
  | .via => if second then 2 else s-f
  | .other => if second then 2 else s-f
  | .wide => if second then 0 else s-f

def earlyA (f : ℚ) : Col → ℚ
  | .single => -1-f
  | .via => 1-f
  | .other => 1-f
  | .wide => -f

def earlyU (f : ℚ) : Col → ℚ
  | .via => 1-f
  | _ => -1-f

def earlyFlex (g : Signal) (P : Board) (A : Body) (b : Branch) (c : Col) :=
  let l := A.time b
  earlyBase g P A c + (g.allow-l.alt)*flexibleOffer P.s b.mode c + l.alt*(P.s-R*P.f) +
    l.st*earlyG P.s P.f b.second c + l.on*earlyA P.f c + l.lift*earlyU P.f c

def S (s : ℚ) (A : Body) := s-1+(r-s)*A.v-A.K
def H (s : ℚ) (A : Body) := w+s-s*A.v-A.K
def share (s q : ℚ) (A : Body) := S s A + q*(C-r*A.v)
def priceSmall (P : Board) (A : Body) :=
  w+r*(A.v-A.vt)/3+r*A.vt-r*P.f*A.vt-P.s*A.v
def priceWide (P : Board) (A : Body) := w+C-P.s*A.v-r*P.f*A.vt
def priceThree (P : Board) (A : Body) := w+C+r*A.v/3-P.s*A.v

inductive Bill
  | ordinary (c : Col)
  | early (b : Branch) (c : Col)
  | receive (actual : Bool)
  | notify
  | lastOne
  | lastTwo (actual : Bool)
  | normal (double : Bool)
  | critical (cut : Cut)
  | pair
  | wide
  | three
  | unkPair
  | ut0
  | ut1
  | ut2
  | unkThree
  | large (width owners : ℚ) (four : Bool)
  | unkLarge (width owners : ℚ)
  deriving DecidableEq

def billsEarly (k : Kind) (miss : Bool) (g : Signal) : List Bill :=
  if flexible k miss then (branches g).flatMap (fun b => columns.map (Bill.early b))
  else columns.map Bill.ordinary

def billsPure (k : Kind) (miss : Bool) (g : Signal) : List Bill :=
  if miss then [] else
    [.receive true,.lastOne,.lastTwo true,.normal false,.normal true] ++
    (if g.notify then [.notify] else []) ++
    (if k.pr then [.receive false,.lastTwo false] else []) ++
    cuts.map Bill.critical

def billsMixed : List Bill :=
  [.pair,.wide,.three,.unkPair,.ut0,.ut1,.ut2,.unkThree,
   .large 4 3 false,.large 4 4 true,.large 5 5 false,
   .unkLarge 4 3,.unkLarge 4 4,.unkLarge 5 5]

def bills (k : Kind) (miss : Bool) (g : Signal) :=
  billsEarly k miss g ++ billsPure k miss g ++ billsMixed

def margin (k : Kind) (g : Signal) (P : Board) (A : Body) : Bill → ℚ
  | .ordinary c => earlyBase g P A c + g.allow*ordinaryOffer P c
  | .early b c => earlyFlex g P A b c
  | .receive real => r*A.v-(A.plan real).D
  | .notify => r*A.v+(A.plan true).x-(A.plan true).c-doc-ex
  | .lastOne => S P.s A-a+P.f*(A.plan true).c-(P.s-1)*(A.plan true).x
  | .lastTwo real => H P.s A-a+P.f*(A.plan real).c-(P.s-2)*(A.plan real).x+(A.plan real).y
  | .normal db => (if db then H P.s A else S P.s A) - P.normal db
  | .critical cut => share P.s (cut.atF P.f) A - P.pureFee (g.eligible k) cut
  | .pair => priceSmall P A - A.K - P.pair false g.sendB
  | .wide => priceWide P A - A.K - P.pair true g.sendB
  | .three => priceThree P A - A.K - P.triple
  | .unkPair => priceSmall P A - A.N + 1-g.hazard + (if g.send then ex else -doc)
  | .ut0 => priceWide P A - A.N + 1-Q
  | .ut1 => priceWide P A - A.N + 1-Q-doc-K*P.f + P.relief
  | .ut2 => priceWide P A - A.N + P.relief - (if g.send then 0 else doc+K*P.f)
  | .unkThree => priceThree P A - A.N + 1-Q-doc-2*K/3
  | .large width owners four => w+(width-2)*C-P.s*A.v +
      (if four then r*A.v/3 else 0) - A.K - owners*K - P.extra
  | .unkLarge width owners => w+(width-2)*C-P.s*A.v - A.N - (owners-1)*K-doc

def Polar (k : Kind) (miss : Bool) (g : Signal) (P Q : Board) (A B : Body) :=
  ∀ c ∈ bills k miss g, 2*(-σ) ≤ margin k g P B c + margin k g Q A c
instance (k : Kind) (miss : Bool) (g : Signal) (P Q : Board) (A B : Body) :
    Decidable (Polar k miss g P Q A B) := by unfold Polar; infer_instance

end R65.Rate
