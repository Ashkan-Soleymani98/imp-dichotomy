#!/bin/sh
set -eu

project_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$project_dir"

if [ -x "$project_dir/.tools/elan/bin/lake" ]; then
  export ELAN_HOME="$project_dir/.tools/elan"
  lake_bin="$project_dir/.tools/elan/bin/lake"
else
  lake_bin=lake
fi

"$lake_bin" build
"$lake_bin" env lean Audit.lean
