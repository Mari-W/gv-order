#!/usr/bin/env python3
"""Check that every name in manifest.json occurs in design.tex.

A name counts as present when design.tex has it as a Rocq name
(\\rocq{name}, or \\rocq{name\\_...} for a family such as compat),
as a rule label (e_new_at as E-New-At), as a macro (\\name) or in a
\\label. Prints the names that are missing and exits 1 if there are any.
"""
import json, re, sys
from pathlib import Path

here = Path(__file__).resolve().parent
tex = (here / "design.tex").read_text(encoding="utf-8")
manifest = json.loads((here / "manifest.json").read_text(encoding="utf-8"))

labels = set(re.findall(r"lab=([^,\]]+)", tex)) | set(re.findall(r"\\ruleLabel\{([^}]*)\}", tex))
macros = set(re.findall(r"\\([A-Za-z]+)", tex))
texlabels = " ".join(re.findall(r"\\label\{([^}]*)\}", tex))

# Names that design.tex states through its notation rather than a Rocq name
# or a macro of the same name: the text that defines each.
NOTATION = {
    "chan": r"\ch{}^{+}", "cend": r"\eo{} & ::= & \ch{}^{+}", "op": r"\cst{} & ::=",
    "expr": r"\tm & ::=", "is_val": r"\val & ::=", "tlabel": r"\ell & ::=",
    "slabel": r"\sigma & ::=", "head_step": r"\judghead{Head steps}", "frame": r"K & ::=",
    "tstep": "T-Act-Ctx", "event": r"\xrightarrow{ev}", "parts": r"\mathsf{parts}(ev)",
    "internal": r"\emph{internal}", "pending": r"\emph{pending}", "run": "A run has",
    "maximal": r"\emph{maximal}", "wfair": r"\emph{weakly fair}",
    "deadlock_free": r"\dfree\,\proc &\iff", "lock_free": r"\lfree\,\proc &\iff",
    "point": r"\judghead{Points and moves}", "pt_dual": r"\dual{\dual{x}} = x",
    "pt_shift": r"x \mapsto \pplus{x}", "pt_field": r"\fld{x}{\kappa}",
    "sel_pt": r"x \overset{\lhd b}{\mapsto} \dual{\fld{x}{\kappa_b}}",
    "bra_pt": r"x \overset{\rhd b}{\mapsto} \fld{x}{\kappa_b}",
    "fact": r"\Fin & \subseteq_{\mathrm{fin}}", "template": r"\Tpl & \subseteq_{\mathrm{fin}}",
    "constraint": r"\cPhi & ::=", "cfacts": r"\cPhi[\bar x] & =",
    "sworld": r"W & = & (A, \cPhi_W)", "sw_lt": r"{\ordW} & =", "swext": r"W \wext W' & \iff",
    "swjoin": r"W_1 \wjoin W_2 & =", "swrestrict": r"W|_{A_0} & =", "w_lt": r"\ordW[R]",
    "rank": r"\varrho : \Point \to \mathsf{Ord}", "mode": r"\rocq{mode := option unit}",
    "acts": r"$\lhead\,\sty$ holds", "teq": r"$\ty \equiv \ty'$ holds",
    "cslack": r"\judghead{Credit slack}", "wf_ty": r"$\wfj{\ty}$ holds",
    "wf_sty": "is contractive", "wf_lenv": r"$\wfj{\lenv}$", "ty_inf": r"$\toinf{\ty}$ and $\toinf{s}$ set",
    "lower_ty": r"\judghead{Lowering by a cost}",
    "lower_prod": r"(\ty_1 \tyotimes \ty_2) - \varepsilon =",
    "lower_sum": r"(\ty_1 \tyoplus \ty_2) - \varepsilon =",
    "lower_ex": r"(\tyexists\bar\iota.\,\ty) - \varepsilon =",
    "lower_conj": r"(\cPhi \tyand_{l} \ty) - \varepsilon =",
    "lower_forall_pt": r"(\tyforall\bar\iota.\,\ty) - \varepsilon =",
    "lower_lenv": r"$\lenv - \varepsilon$ lowers",
    "lenv_split": r"split $\lenv_1, \lenv_2$", "lenv_unl": r"$\unl\,\lenv$ holds",
    "hctx": r"\cGamma ::=", "future": r"F = X \cup \up{h}",
    "ord_le": r"\cGamma \vdash_W x \preccurlyeq y \iff", "holds": r"\cGamma \vdash_W \cPhi[\bar x] \iff",
    "below_fut": r"h \prec X \cup \up{h'} \iff", "below_ap": r"x \prec H \iff",
    "le_ap": r"l \preccurlyeq H \iff", "fut_held": r"F \held H =",
    "new_ok": r"$\mathsf{new\_ok}_\Mode$, a field", "lenv_at": r"$\lenv_{\bar\eo{}}(\senv \cup \cTheta_B)$ is",
    "senv_dual": r"$\dual{\senv_C}$ holds",
    "own_map": r"The ownership map $\hmap$", "env_of": r"\erasethr{\hmap}(\eo{}) =",
    "ends_of": r"\hmap(i) = \{", "env_thread": r"\hmap|_i = \hmap", "pt_of": r"\hpt(\eo{}) = x",
    "idle_at": r"\idle\,\eo{} \iff", "tag": r"i{:}\,\cTheta \text{ tags",
    "move_to": r"\hmap[\eo{} \mapsto^{\circ} y](\eo{}) =", "forget": r"\hforget_D(\hmap) =",
    "open": r"\hopen_{\senv_e}(\hmap) =",
    "Ix": r"The index $\ix$ is an ordinal", "cost": r"The cost table $\chi_\Mode$",
    "ev_cost": "at the cost of the event", "at_cost": r"\mathsf{at}\ \cTheta'\eff{\varepsilon'}$ is",
    "lower": r"$\cTheta - 1$ lowers", "Step_t": r"\judghead{Conditions on session steps}",
    "ready_p": r"$\ready_R(\senv, \proc)$ holds", "ready_threads": r"\ready^{\hmap}_R(\proc)}$ holds",
    "step": r"\stepXi_C(ev, \hmap)", "next": r"\hmap \upd{ev} \hmap' \ghost_{C'} \hmap''",
    "sent": r"\mathsf{sent}(\cTheta_e, \senv_e)", "recv": r"\recvp(\ifc_C(\hmap_0)",
    "arrive": r"\harrive(\cTheta, \cTheta_2) \iff", "pair": r"\hpair(\sty^{m,\bnd}, \sty'^{m',\bnd'}) \iff",
    "pair_skip": r"\hpairi(\ldots) \iff", "matched": r"\hpairs(\hmap, \hmap', \cTheta_v, \cTheta_e, \senv_e) \text",
    "Step_p": r"\judghead{Conditions on internal steps and offers}",
    "G": r"$\delta \in \mathcal{G}^{R}_{\ix}\llbracket \cTheta \vdash \lenv \rrbracket$ holds",
    "sem_typed": r"\lenv \semt^{X}_{R,\Mode} \tm : \ty\eff{\varepsilon} &\iff",
    "sem_ptyped": r"\hmap \semt_{W,\Mode} \proc : \ty &\iff",
    "sem_lf": r"\senv \semlf_{W} \proc : \ty &\iff", "erase_annot": r"$|t|$ is its erasure",
    "sequiv": r"equivalence $\sty \approx \sty'$ are", "ord": r"\judghead{The order judgment}",
}
FAMILIES = {"compat"}  # named per rule, as compat_e_send

def present(name):
    esc = name.replace("_", r"\_")
    if r"\rocq{" + esc + "}" in tex:
        return True
    if name in FAMILIES and r"\rocq{" + esc + r"\_" in tex:
        return True
    if "-".join(p.capitalize() for p in name.split("_")).lower() in {l.lower() for l in labels}:
        return True
    if name in macros:
        return True
    if name in NOTATION and NOTATION[name] in tex:
        return True
    return re.search(r"(^|[:\s-])" + re.escape(name) + r"($|\s)", texlabels) is not None

missing = [(s["id"], e["name"]) for s in manifest["sections"]
           for e in s["entries"] if not present(e["name"])]
total = sum(len(s["entries"]) for s in manifest["sections"])
for sec, name in missing:
    print(f"missing: {sec}/{name}")
print(f"{total - len(missing)} of {total} manifest names found in design.tex")
sys.exit(1 if missing else 0)
