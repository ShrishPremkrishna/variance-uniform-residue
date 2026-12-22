#!/usr/bin/env bash
# Clean build with warnings as errors, comparison of statements and axioms with audit.txt, and a second pass
# through the Lean kernel, one module at a time to spare memory.
#   LEAN_PACKAGE_DIR=/path/to/.lake/packages ./check.sh
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PACKAGE_DIR:?set LEAN_PACKAGE_DIR to the .lake/packages folder with Mathlib}"
if grep -nwE 'sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|set_option' ResidueVariance/*.lean; then
  echo "found a disallowed shortcut" >&2; exit 1
fi
rm -rf .lake/direct
mkdir -p .lake
make -j"${JOBS:-2}" WERROR=1 | tee .lake/build.log
grep -vE '^built ' .lake/build.log | diff -u audit.txt -
LIBS=$(printf '%s:' "$LEAN_PACKAGE_DIR"/*/.lake/build/lib/lean)
CHECKER="$(dirname "$(PATH="$PATH:$HOME/.elan/bin" elan which lean)")/leanchecker"
for f in ResidueVariance/*.lean; do
  m=$(basename "$f" .lean); [ "$m" = Audit ] && continue
  LEAN_PATH=".lake/direct:$LIBS" "$CHECKER" "ResidueVariance.$m"
  echo "replayed $m"
done
echo VERIFIED
