#!/usr/bin/env bash
set -euo pipefail

version="${RCN_VERSION:-}"
if [[ -z "${version}" ]]; then
	version="$(git describe --tags --exact-match 2>/dev/null || git describe --tags --always --dirty 2>/dev/null || echo dev)"
fi
if [[ -z "${version}" ]]; then
	version="dev"
fi

printf 'STABLE_RCN_VERSION %s\n' "${version}"
