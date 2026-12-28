#!/usr/bin/env bash
# Download the public versioned originals to a local, untracked directory.
set -eu
cd "$(dirname "$0")"
mkdir -p papers
while read -r digest path; do
    if [ ! -f "$path" ]; then
        version=$(basename "$path" .pdf)
        curl -fLSs --max-time 90 --retry 2 "https://arxiv.org/pdf/$version" -o "$path.part"
        mv "$path.part" "$path"
        sleep 3
    fi
done < SHA256SUMS
sha256sum -c SHA256SUMS
