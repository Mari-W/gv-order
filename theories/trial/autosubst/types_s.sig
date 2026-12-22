-- Types of GV≺ (theories/types/Types.v), well scoped (fin n), with the
-- variadic binders of the current development: ∃ιs.T and ∀ιs.T bind n
-- points, ∀αs.T binds k session variables, and a payload ?(∃ιs.T) binds
-- m points. Points and the dual variable as in types_u.sig.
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
TExP (n : nat) : (bind <n, pt> in ty) -> ty
TAllP (n : nat) : (bind <n, pt> in ty) -> ty
TAllS (k : nat) : (bind <k, sty> in ty) -> ty
TImp : lb -> "list" (pt) -> facts -> ty -> fuel -> ty
TAnd : lb -> "list" (pt) -> facts -> ty -> ty

SRcv (m : nat) : (bind <m, pt> in ty) -> sty
SSnd (m : nat) : (bind <m, pt> in ty) -> sty
SEnd : sty
SMu : (bind sty in sty) -> sty
SDual : sty -> sty
SSkip : sty
SSeq : sty -> sty -> sty
SPlus : sty -> sty -> sty
SWith : sty -> sty -> sty
