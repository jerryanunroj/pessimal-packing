#!/bin/sh
# Full replay by default. Pass --phase sample for just the eight-point tree.
set -eu
cd "$(dirname "$0")"
exec "${PYTHON:-python3}" -B kernel/run.py "$@"
