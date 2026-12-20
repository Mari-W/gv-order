-- Types of GV≺ with the polarity flag (R6.3), hybrid as types_h.sig.
-- Autosubst has one variable constructor per sort, taking only an index,
-- so the flag is the low bit of the index: α is SVar (2a) and α‾ is
-- SVar (2a+1). Every session binder (µα, one step of ∀αs) binds the
-- pair α, α‾, hence "bind sty, sty". No SDual constructor.
-- Points, bounds and constraints are external as in types_h.sig.
ty : Type
sty(SVar) : Type
nat : Type
point : Type
ubound : Type
lbound : Type
bcs : Type
fuel : Type
tix : Type
option : Functor

TUnit : ty
TLolli : ubound -> lbound -> fuel -> ty -> ty -> fuel -> ty
TProd : ty -> ty -> ty
TSum : ty -> ty -> ty
TBox : "option" (point) -> fuel -> ty -> ty
TSess : sty -> point -> fuel -> tix -> ty
TExP : nat -> ty -> ty
TAllP : nat -> ty -> ty
TAllS : (bind sty, sty in ty) -> ty
TImp : lbound -> bcs -> ty -> fuel -> ty
TAnd : lbound -> bcs -> ty -> ty

SRcv : nat -> ty -> sty
SSnd : nat -> ty -> sty
SEnd : sty
SMu : (bind sty, sty in sty) -> sty
SSkip : sty
SSeq : sty -> sty -> sty
SPlus : sty -> sty -> sty
SWith : sty -> sty -> sty
