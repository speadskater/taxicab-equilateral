#!/usr/bin/env bash
set -euo pipefail

if [ -d "${HOME}/.elan/bin" ]; then
  case ":${PATH}:" in
    *":${HOME}/.elan/bin:"*) ;;
    *) export PATH="${HOME}/.elan/bin:${PATH}" ;;
  esac
fi

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "${ROOT}"

usage() {
  cat >&2 <<'EOF'
Usage:
  ./scripts/lean_queue.sh build [lake build args...]
  ./scripts/lean_queue.sh audit
  ./scripts/lean_queue.sh run -- <cmd...>
EOF
  exit 2
}

if [ "$#" -lt 1 ]; then
  usage
fi

mode="$1"
shift

case "${mode}" in
  build)
    cmd=(lake build "$@")
    ;;
  audit)
    if [ "$#" -gt 0 ]; then
      echo "Unexpected arguments for audit: $*" >&2
      usage
    fi
    cmd=(lake env lean -j1 -M15000 scripts/Audit.lean)
    ;;
  run)
    if [ "${1:-}" = "--" ]; then
      shift
    fi
    if [ "$#" -lt 1 ]; then
      usage
    fi
    cmd=("$@")
    ;;
  *)
    usage
    ;;
esac

if command -v systemd-run >/dev/null 2>&1 && systemd-run --user --scope --quiet true >/dev/null 2>&1; then
  runner=(
    systemd-run --user --scope --quiet
    -p MemoryMax=16G
    -p MemorySwapMax=0
    env LEAN_NUM_THREADS=1
    "${cmd[@]}"
  )
else
  runner=(env LEAN_NUM_THREADS=1 "${cmd[@]}")
fi

DEV_QUEUE="$(command -v dev-queue || true)"
if [ -n "${DEV_QUEUE}" ] && [ -x "${DEV_QUEUE}" ]; then
  exec "${DEV_QUEUE}" run \
    --repo taxicab-equilateral \
    --label "lean-${mode}" \
    --slots 2 \
    --mem-mb 16384 \
    --resource taxicab-lean \
    -- "${runner[@]}"
fi

exec "${runner[@]}"
