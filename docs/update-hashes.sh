#!/bin/sh
# Rewrite SHA256SUMS.txt. Maintainer use, before a release.
set -eu
cd "$(dirname "$0")/.."
git ls-files -z --cached --others --exclude-standard | grep -zvx 'SHA256SUMS.txt' | sort -z | xargs -0 shasum -a 256 > SHA256SUMS.txt
wc -l < SHA256SUMS.txt
