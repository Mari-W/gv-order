#!/bin/sh
# Regenerate the Autosubst output of this trial.
#
# AS2 is the autosubst-ocaml binary, built from the rocq-9.0 branch of
# https://github.com/uds-psl/autosubst-ocaml (commit d289f1d) with two
# one-line patches for Rocq 9.2 (autosubst-rocq92.patch; see the report,
# .claude/notes/redesign/autosubst-trial-2026-12-20.md).
# Run from this directory.
#
# The static library (core.v, unscoped.v, fintype.v) is committed in a
# patched form (Rocq 9 import paths, and the eta case of fsimpl in
# unscoped.v), so every run passes -no-static to keep it.
# -allfv is left out: its output does not compile under Rocq 9.2.
set -e
: "${AS2:?set AS2 to the autosubst binary}"

# A prelude (-p) replaces the generated imports, so each prelude carries
# its own Require lines, with the static files under GV.trial.autosubst.
"$AS2" expr.sig -s urocq -p expr_prelude.v -o expr_gen.v -f -no-static
"$AS2" types_u.sig -s urocq -p types_u_prelude.v -o types_u_gen.v -f -no-static
"$AS2" types_s.sig -s rocq -p types_s_prelude.v -o types_s_gen.v -f -no-static
"$AS2" types_h.sig -s urocq -p types_h_prelude.v -o types_h_gen.v -f -no-static
"$AS2" types_p.sig -s urocq -p types_h_prelude.v -o types_p_gen.v -f -no-static
