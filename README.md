# Algebraic formalization for Whittaker coefficients on split G₂

Companion Lean project for Yuxuan Ge, *Whittaker coefficients of cuspidal representations of G₂*.

This project contains formalized algebraic identities arising in the proof of the local comparison in Sections 9–12 and Appendix A of the paper. It includes the split octonion calculations, the pinned root-coordinate and divided-power relations of $E_7$, the selected five root exchanges, the Albert and half-spin coordinate dictionaries, the symplectically self-adjoint nilpotent chart, and determinants used in the change of measures.

## Reproduce the checks

Requirements:

- Lean 4.24.0 (pinned in `lean-toolchain`), with Lake. No external Lean packages or Mathlib are required.
- Python 3 and Bash.

From this directory, run

```bash
bash verify.sh --clean --index
```

The command discards the local Lake build directory, builds the computation modules and the integrated import `G2.lean`, and executes `Check.lean`. The Python script checks the source hashes and the full list of explicit theorem/lemma declarations, then compares the transitive axiom dependencies reported by Lean against the frozen theorem index. It also checks for incomplete proofs and other escape hatches. The types and proofs themselves are checked by Lean, not by Python.

Use `bash verify.sh --index` to reuse previously compiled modules. A clean build can take a substantial amount of time. On a fresh clone, when using Elan, the toolchain file selects the indicated version automatically.

## Verified release

The clean build of this release completed successfully. See [verification/BUILD_RESULT.md](verification/BUILD_RESULT.md) and the complete [verification/CLEAN_BUILD.log](verification/CLEAN_BUILD.log).

## Reading the code

See [VERIFICATION_MAP.md](VERIFICATION_MAP.md) for the correspondence between the paper and the principal checked declarations. The complete list of 717 named theorem/lemma declarations in 77 computation modules is in [verification/THEOREM_INDEX.tsv](verification/THEOREM_INDEX.tsv). The file [verification/SOURCE_SHA256SUMS](verification/SOURCE_SHA256SUMS) records the exact sources. The implementation is deliberately self-contained and uses the algebra interfaces available in Lean's core distribution.

## Scope

The project checks explicit formulas in coordinate models, universal polynomial identities, finite root-system certificates, and determinant calculations. It does not construct the full abstract exceptional algebraic group or its analytic minimal representation in Lean. The harmonic-analytic realization, smooth-vector arguments, Fourier inversion on local fields, Haar measure normalization, global Fourier expansions and local adjunction require the mathematical arguments in the paper. The identities over arbitrary commutative rings (where stated) do not assert an analytic theorem in residue characteristic two.

## Citation and publication

Cite the accompanying paper and the particular release of these Lean sources used in your work. The public repository is https://github.com/yuxuan-ge/G2-Whittaker-Lean. No code license has been specified for this release.
