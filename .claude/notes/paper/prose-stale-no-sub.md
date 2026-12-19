# Prose made stale by no-sub, 2026-12-19

The typing judgment types up to ≈ and has no relation $\ty \leq \ty'$. E-Sub is replaced by E-Eqv, $\ty \equiv \ty'$ at the same cost. Four rules carry slack. E-Abs and E-Box give a body of cost $\varepsilon$ any latent cost $\varepsilon' \geq \varepsilon$. E-App passes an argument $\tm_2 : \ty_2$ with $\ty_2 \geq \ty$, and E-Send a payload with $\ty'\lf{-1} \geq \payload{\ty}{x}$. $\ty \geq \ty'$ is "credits that fall" (Rocq `crT`, figure fig:typing-boxsub-sub, rules Cr-*): the same shape up to ≈, the fuel of ends and closures no higher, costs equal. In the deadlock-free instance it is $\ty \equiv \ty'$. The rules Sub-Sess, Sub-Unit, Sub-Prod, Sub-Sum, Sub-Arr, Sub-Box, Sub-Forall-Pt, Sub-Forall-Sess, Sub-Imp, Sub-Ex and Sub-Conj are gone, and with them their labels. DF typing ([dftyped]) is at some cost, no longer at cost ∞. The figures, paper/gen, the map and the talk are updated. The prose is not.

## Paragraphs

- paper/3-typing.tex:26. "\ruleref{E-Abs} and \ruleref{E-Box} set the latent cost of the closure to the cost $\varepsilon$ of the body." True now: to any $\varepsilon' \geq \varepsilon$. "Session subtyping $\sty \ssub \sty'$ asks ... (\cref{fig:typing-boxsub})." True now: no rule reads $\ssub$. A session type compares by $\approx$, and the credits of an argument or a payload may lie above those of the parameter or the protocol (fig:typing-boxsub-sub).
- paper/3-typing.tex:65. "$\ty \leq \tyB$ is subtyping, read under the $\cGamma$ and $W$ of the rule (\cref{fig:typing-boxsub}). \ruleref{Sub-Ex} writes $\cGamma$ because it extends $\cGamma$." True now: $\ty \geq \tyB$ (credits that fall) reads no $\cGamma$ and no $W$. \ruleref{Sub-Ex} is an undefined reference.
- paper/3-typing.tex:91 (PAR). "subtyping and structural rules". True now: E-Eqv, structural rules and credits that fall.
- paper/6-algorithmic.tex:5 (PAR). "annotations record the choices of E-New, E-Force, E-Sub, E-Pack and E-Open". True now: E-Eqv. An ascription $(t : \ty)^{\varepsilon'}$ synthesizes the cost of $t$ and asks it at most $\varepsilon'$ (`a_asc`).
- Any prose that says an application checks its argument: Syn-App now synthesizes the argument and asks $\ty_2 \geq \ty$ (`a_app`).

## Figure captions and tables edited here

- paper/figures/typing-boxsub.tex: E-Sub is E-Eqv (label rule:E-Eqv). The second figure (label fig:typing-boxsub-sub kept) is "Credits that fall" with rules Cr-Sess, Cr-Arr, Cr-Prod, Cr-Sum, Cr-Ex, Cr-Conj, Cr-Eqv.
- paper/figures/typing-core.tex: E-App with $\tm_2 : \ty_2$ and $\ty_2 \geq \ty$, E-Send with $\ty'\lf{-1} \geq \payload{\ty}{x}$.
- paper/figures/typing-rest.tex: E-Abs with $\lf{\varepsilon \leq \varepsilon'}$, latent cost $\varepsilon'$.
- paper/figures/typing-orders.tex: E-Box with $\lf{\varepsilon \leq \varepsilon'}$, latent cost $\varepsilon'$.
- paper/6-algorithmic.tex:38, 42 (oracles table): no Sub-Ex, no $\ssub$.
