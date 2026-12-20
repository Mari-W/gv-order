-- Terms of GV≺ (theories/lang/Syntax.v), with Op k v and new.
-- The variable constructor is EVar: "Var" clashes with the class Var of unscoped.v.
-- prim, cend and bool are external types, imported by the prelude.
expr(EVar) : Type
prim : Type
cend : Type
bool : Type

EUnit : expr
Chan : cend -> expr
Lam : (bind expr in expr) -> expr
App : expr -> expr -> expr
Pair : expr -> expr -> expr
LetU : expr -> expr -> expr
LetP : expr -> (bind expr, expr in expr) -> expr
Inj : bool -> expr -> expr
Case : expr -> (bind expr in expr) -> (bind expr in expr) -> expr
EBox : (bind expr in expr) -> expr
ENew : expr
Op : prim -> expr -> expr
