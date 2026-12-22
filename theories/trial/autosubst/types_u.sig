-- Types of GV≺ (theories/types/Types.v), unscoped, unary binders only.
-- Autosubst-ocaml refuses variadic binders in unscoped mode, so
-- ∃ιs.T, ∀ιs.T and ∀αs.T are chains of one-variable binders, and a
-- payload ?(∃ιs.T) is a ty whose leading ∃s bind the payload points.
--
-- Points are the free syntax over a variable (ι), a constant, the
-- shift x⁺, the dual x‾ and the field x·κ. The normal form of
-- types/Points.v (name, polarity, offset) is recovered by PointsGlue.v.
--
-- The dual session variable α‾ is SDual (SVar α): Autosubst allows one
-- variable constructor per sort, so SVarD becomes a dual constructor.
pt(PVar) : Type
ub : Type
lb : Type
ty : Type
sty(SVar) : Type
nat : Type
fuel : Type
tix : Type
facts : Type
list : Functor
option : Functor

PConst : nat -> pt
PShift : pt -> pt
PDual : pt -> pt
PField : pt -> nat -> pt

UNone : ub
UPt : pt -> ub
UTop : ub

LNone : lb
LBot : lb
LPt : pt -> lb

TUnit : ty
TLolli : ub -> lb -> fuel -> ty -> ty -> fuel -> ty
TProd : ty -> ty -> ty
TSum : ty -> ty -> ty
TBox : "option" (pt) -> fuel -> ty -> ty
TSess : sty -> pt -> fuel -> tix -> ty
TExP : (bind pt in ty) -> ty
TAllP : (bind pt in ty) -> ty
TAllS : (bind sty in ty) -> ty
TImp : lb -> "list" (pt) -> facts -> ty -> fuel -> ty
TAnd : lb -> "list" (pt) -> facts -> ty -> ty

SRcv : ty -> sty
SSnd : ty -> sty
SEnd : sty
SMu : (bind sty in sty) -> sty
SDual : sty -> sty
SSkip : sty
SSeq : sty -> sty -> sty
SPlus : sty -> sty -> sty
SWith : sty -> sty -> sty
