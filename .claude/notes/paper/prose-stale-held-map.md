# Prose made stale by the held map, 2026-12-18

Branch held-map (worktree agent-aeaf81f2efa093a91) presents the lock-free obligations as the one map of the Rocq (`held`), written $\Xi$ (macro `\hmap`). The figures fig:proc-obl, fig:proc-conds and fig:proc-next, paper/gen, the map and the talk are updated. The prose of paper/4-relation.tex is not. The macros `\live`, `\erasethr`, `\sendenv`, `\hdec` stay defined, so the prose still builds.

The new names, all defined in fig:proc-conds and fig:proc-next:

- $\Xi$, entries $i{:}\,S_x^{a,m,u}$ outside $C$ and $i{:}\,\bullet_x^{a,m,u}$ on $C$. $\Xi(i)$ is a set of ends. $\Sigma = \mathsf{ifc}_C(\Xi)$ is the interface without owners. $\lfloor\Xi\rfloor$ drops the owners of the whole map.
- $\mathsf{idle}\,o$ replaces $\neg\mathsf{live}\,o$. $\bullet \not\doteq \mathsf{Skip}$.
- $\Xi' \leq \Xi -_{i,X} 1$ (hlow i X) replaces $(\Sigma'; \Psi') \leq (\Sigma \setminus o; \Psi) -_i 1$. $\Xi' = \Xi -_{i,X} 1$ is the exact one (hlmax), used by Q-Recv.
- $\Xi' \leq \Xi -^{M}_{i \to j} 1$ (hmove) replaces $\Theta' \leq \Theta - 1$ and $\Theta_\Psi' \leq \Theta_\Psi - 1$.
- Q-Send: $\mathsf{sent}(\Theta_e, \Sigma_e)$, $\mathsf{out}_i(\Xi, \Sigma_v \cup \Theta_e, \Theta_v)$ (hsend_out), $\Xi \Rrightarrow^{\mathrm{dom}\,\Theta_v}_{i,o} \Xi'$ (hsnd, with $\mathsf{open}_M$ = hopen), $\mathsf{matched}(\Xi, \Xi', \Theta_v, \Theta_e, \Sigma_e)$ (the remaining conjuncts of mq_send). The relation $\Sigma_v, \Sigma_r; \Psi \Rrightarrow_{i,v} \Theta_v, \Sigma_r'; \Psi'$ and $\Sigma_r'$ are gone. The deadlock-free payload is $\Sigma_v \cup \Theta_e$ and the continuation $(\Sigma_r \cup \Sigma_e)[o \mapsto S_{x^+}]$, written inline.
- Q-Recv: $\Xi_1 = \Xi -_{i,o} 1$, $\Xi_0 = \Xi_1[o \mapsto i{:}\,S^{m,m,u}_{x^+}]$, $\Sigma_0 = \Sigma[o \mapsto S_{x^+}]$, $\mathsf{arrive}(\Xi_0, \Theta_2)$ (mwf, finite tickets, mrecv_ok). recv is the deadlock-free ifc_recv only; its former shaded part is $\mathsf{arrive}$.
- $\mathsf{pair}$ (mpair) and $\mathsf{pair}_{\mathsf{Skip}}$ (mpairi). The name $\mathsf{pairs}$ was taken by thm 4.9, so the send conjuncts are $\mathsf{matched}$.
- $\mathsf{owned}(P, \Xi)$, $\mathsf{ready}^{\Xi}_R(P)$, $\mathsf{forget}_D(\Xi)$, $\Xi \longrightarrow_\tau \Xi'$, $\Xi \rightharpoonup_\tau \Xi_0$, $\mathsf{create}^D(\Xi_0, \Xi_a)$.

## Displays and tables outside the figures (not edited, they sit in definitions)

- paper/4-relation.tex:14 (def:rel-anatomy). $\proc \in \Prel{R}{\ix}{\senv\lf{; \Psi}}{\ty}$. Now $\Prel{R}{\ix}{\lfalt{\senv}{\hmap}}{\ty}$, as in fig:proc-obl.
- paper/4-relation.tex:23-24 (def:rel-anatomy table). "$\senv$ … with their end types and owners" and the row "$\Psi$, restricted ends of the process, each with its owner, point, fuel, tickets and bound". Now one row for $\Xi$ (each owned end with its owner and entry, the restricted ends at $\bullet$), and $\senv$ has no owners.
- paper/4-relation.tex:353 (def:lf-judgment display). $\exists \senv', \Psi.\ \erasethr{\senv'} = \senv^{\top} \land \proc \in \Prel{R}{\ix}{\senv'; \Psi}{\ty}$. Now $\exists \hmap.\ \mathsf{ifc}_C(\hmap) = \senv^{\top} \land \proc \in \Prel{R}{\ix}{\hmap}{\ty}$ (map block sj-all, talk theorems frame).

## Paragraphs

- paper/4-relation.tex:105 (PAR comment, not edited). Still accurate as a plan line.
- paper/4-relation.tex:119 (def:proc-rel). "$\ready^{\senv,\Psi}_{R'}(\proc)$ is the thread readiness of \cref{fig:proc-conds}". Now $\ready^{\hmap}_{R'}(\proc)$. "The interface $\senv$ maps each end … to its end type" holds, in the lock-free instance $\senv = \mathsf{ifc}_C(\hmap)$.
- paper/4-relation.tex:333 (def:lf-rel). "$\proc \in \Prel{R}{\ix}{\senv; \Psi}{\ty}$ … through two finite maps of obligations." Now one map $\hmap$.
- paper/4-relation.tex:335-337. The two kinds of obligation $\senv(\eo{}) = i{:}\,\sty_x^{a,m,\bnd}$ and $\Psi(\eo{}) = i{:}\,x^{a,m,\bnd}$, "$\Psi$ has both ends of a restricted channel or neither". Now $\hmap(\eo{}) = i{:}\,\sty_x^{a,m,\bnd}$ outside $C$ and $i{:}\,\hres_x^{a,m,\bnd}$ on $C$, both-or-neither for $\hmap$ on $C$.
- paper/4-relation.tex:338. "$\senv(i)$ and $\Psi(i)$ … $\erasethr{\senv}$ drops the owners … $\hpt(\eo{})$ is the point of $\eo{}$ in either map. $\mathcal{V}$, $\sendp$ and $\recvp$ read $\erasethr{\senv}$. An end of $\Psi$ is live, and an end of $\senv$ is live when its protocol is not $\Skip$." Now $\hmap(i)$, $\erasethr{\hmap}$, $\senv$ has no owners, $\idle$ in place of live, $\hres$ is never idle.
- paper/4-relation.tex:340. "$\howned(\proc, \senv, \Psi)$ … $\pfree\,\erasethr{\senv}$ … Both ends of a restricted channel are in $\Psi$ … the owner of a live end can step … outside $\senv$ and $\Psi$." Now $\howned(\proc, \hmap)$, $\pfree\,\senv$, in $\hmap$, an end that is not idle.
- paper/4-relation.tex:341. "$\ready^{\senv,\Psi}_R(\proc)$ … each other live end that $i$ owns, in $\senv(i)$ or $\Psi(i)$." Now $\ready^{\hmap}_R(\proc)$, each other end in $\hmap(i)$ that is not idle.
- paper/4-relation.tex:342. "the continuation has $\senv_r'$ and $\Psi'$ … moves each dual that stays from $\Psi$ to $\senv$, with its owner and its protocol in $\senv_e$. A channel with neither end in $\Psi$ …". Now the payload $\cTheta_v$ by $\hout_i$, the continuation $\hmap'$ by the sender update (hsnd: lower $i$ off $o$ and $M$, $\hopen_M$ gives protocols to the duals that stay, drop $M$, $o$ at its tickets), and the pairing conditions $\hpairs$ (rendered $\mathsf{matched}$).
- paper/4-relation.tex:343. "$(\senv'; \Psi') \leq (\senv; \Psi) \hdec{i}$ … $\cTheta' \leq \cTheta - 1$ and $\cTheta_\Psi' \leq \cTheta_\Psi - 1$ … $\hforget_D$ moves the obligations … from $\senv$ to $\Psi$". Now $\hmap' \leq \hmap \hdecx{i}{X}$ and the exact $\hmap' = \hmap \hdecx{i}{X}$ of Q-Recv, the move $\hmap' \leq \hmap \hmv{M}{i}{j}$, and $\hforget_D(\hmap)$ sets the protocol to $\hres$ and drops idle ends. Q-Recv now lowers by exactly one unit and asks $\harrive$.
- paper/4-relation.tex:344. "$(\senv; \Psi) \hnext{\tau} (\senv'; \Psi')$ … $(\senv; \Psi) \hself{\tau} (\senv'; \Psi_0)$ … two changes of $\Psi_0$ … adds obligations … to $\Psi$ … when $\eo{}_1$ and $\dual{\eo{}_1}$ are in $\Psi$ … keeps an interface end $\eo{}_2$ at $\Skip$". Now $\hmap \hnext{\tau} \hmap'$, $\hmap \hself{\tau} \hmap_0$, creation and discharge on $\hmap_0$. The first link case reads $\eo{}_1, \eo{}_2 \in \mathrm{dom}\,\hmap$ (hlink), the last case gives the idle interface end $\eo{}_2$ a new entry at a protocol above its own.
- paper/4-relation.tex:345. "An end of $\Psi$ gets its point in four ways." Now an end of a restricted channel in $\hmap$.
- paper/4-relation.tex:355 (def:lf-judgment). "the judgment chooses the owners of $\senv'$ and the restricted ends $\Psi$". Now it chooses $\hmap$.
- paper/4-relation.tex:380. "by the fuel of $\dual{\eo{}}$ in $\Psi$". Now in $\hmap$.

## Figure captions

Unchanged and still accurate: fig:proc-obl, fig:proc-conds ("on obligations"), fig:proc-next.
