-- Types of GV≺, hybrid: points stay the hand-written normal forms of
-- types/Points.v and are external here, together with the bounds and
-- constraints that mention them. Autosubst sees only the session
-- variables. ∀αs is a chain of one-variable binders (unscoped mode has
-- no variadic binders), and α‾ is SDual (SVar α).
-- Point binders (∃ιs, ∀ιs, payloads) are invisible to Autosubst: they
-- keep their arity n and the hand-written pinst_ty of Types.v.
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
TAllS : (bind sty in ty) -> ty
TImp : lbound -> bcs -> ty -> fuel -> ty
TAnd : lbound -> bcs -> ty -> ty

SRcv : nat -> ty -> sty
SSnd : nat -> ty -> sty
SEnd : sty
SMu : (bind sty in sty) -> sty
SDual : sty -> sty
SSkip : sty
SSeq : sty -> sty -> sty
SPlus : sty -> sty -> sty
SWith : sty -> sty -> sty
