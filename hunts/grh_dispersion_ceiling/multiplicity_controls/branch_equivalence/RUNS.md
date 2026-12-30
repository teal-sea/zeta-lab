# Execution and verification record


## Executed

* Command: `python3 -IB hunts/grh_dispersion_ceiling/multiplicity_controls/branch_equivalence/check_branch_equivalence.py` from the repository root.
* First execution exit: 0; replay exit: 0.
* Replay stdout byte-equal: True.
* Captured stdout: `stdout.json`; runner metadata: `execution.json`.
* One CPU affinity: [0]; address-space cap: 629145600 bytes; CPU cap: 30 seconds; per-run subprocess timeout: 30 seconds.
* Measured two-run elapsed: 0.23341095900104847 seconds; maximum child RSS: 12128 KiB; stderr empty.
* Exact rational segment samples: 505; exact two-site fixtures: 4; repeated-site link masks: 1372; cell-tail cases: 100.
* Deliberately changed adverse assertions rejected: 9; unexpected adverse survivors: 0. Identities and graph inequalities all passed.

## Mathematical verification level

The written argument supplies the reverse inequality with loss 1005N/(4K)+O_A(log T), joins it to the existing upper inequality, and proves both limsup and liminf height-first equalities. It also proves the corresponding equality after subtracting the exact repeat count at each height. This is an ordinary analytic derivation from the explicitly listed upstream inputs, not an independently reviewed or kernel-checked theorem.

The finite diagnostic checks selected algebraic and combinatorial mechanisms only. No actual zeta-zero computation or high-height run was performed. No independent review of the fixed-radius pair transfer or the separate Xu/Young arithmetic transfer was performed. The decimal 0.1436296658 remains conditional on that separate transfer. The prevalence of positive height-first contacts, and whether their density is zero, remain unresolved.
