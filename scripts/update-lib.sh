#!/usr/bin/env bash
# Rewrites PacCheck.lean to import every module of the library.  CI runs this
# and fails if PacCheck.lean changes, i.e. if a module was left out.
cd "$(dirname "$0")/.." || exit 1
find PacCheck -name '*.lean' | LC_ALL=C sort |
  sed 's/\.lean$//; s|/|.|g; s/^/import /' > PacCheck.lean
