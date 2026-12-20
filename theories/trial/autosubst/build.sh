#!/bin/sh
# Compile the trial files in dependency order, outside the main build.
# Needs lang/Syntax.vo and types/Points.vo (make lang/Syntax.vo types/Points.vo).
# Run from theories/: sh trial/autosubst/build.sh [file ...]
set -e
ulimit -s 1000000 2>/dev/null || true
FILES=${*:-"core unscoped fintype expr_gen ExprGlue types_u_gen types_s_gen types_h_gen types_p_gen PointsGlue ScopedGlue HybridGlue PolarityGlue"}
for f in $FILES; do
  echo "== $f"
  rocq compile -R . GV -w -notation-overridden,-deprecated-from-Coq,-deprecated-dirpath-Coq "trial/autosubst/$f.v"
done
