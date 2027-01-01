#!/usr/bin/env bash
# Invoke from this directory. Each label is a new, immutable capture basename.
set -euo pipefail
label=${1:?usage: bash run.sh LABEL SCRIPT [ARGS...]}
shift
[[ $label =~ ^[a-zA-Z0-9._-]+$ && $label != .* ]]
if [[ -e $label.stdout || -e $label.stderr || -e $label.receipt ]]; then
    printf 'Refusing to overwrite run %s.\n' "$label" >&2
    exit 2
fi
available=$(taskset -pc $$)
cpu=${available##*: }
cpu=${cpu%%[-,]*}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export BLIS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1 PYTHONNOUSERSITE=1 LC_ALL=C
unset PYTHONPATH PYTHONHOME PYTHONOPTIMIZE
python=${PYTHON_BIN:-/usr/bin/python3}
cmd=(taskset -c "$cpu" timeout -k 2s 97s prlimit --as=891289600:891289600 --cpu=97:98 -- "$python" -B -u "$@")
{
    printf 'started_utc=%s\n' "$(date -u +%FT%TZ)"
    printf 'affinity_available=%s\n' "$available"
    printf 'thread_limit=1\ncommand='
    printf '%q ' "${cmd[@]}"
    printf '\n'
} > "$label.receipt"
set +e
if [[ -x /usr/bin/time ]]; then
    /usr/bin/time -f 'elapsed_seconds=%e peak_rss_kib=%M user_seconds=%U sys_seconds=%S' -a -o "$label.receipt" "${cmd[@]}" > "$label.stdout" 2> "$label.stderr"
else
    "${cmd[@]}" > "$label.stdout" 2> "$label.stderr"
fi
status=$?
set -e
printf 'exit_status=%s\nfinished_utc=%s\n' "$status" "$(date -u +%FT%TZ)" >> "$label.receipt"
exit "$status"
