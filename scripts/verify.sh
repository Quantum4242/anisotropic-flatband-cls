#!/usr/bin/env bash
set -euo pipefail
lean --version
lake update
lake exe cache get
lake build
