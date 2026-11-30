# Verification record

## Status

**Passed:** user-provided online Lean compilation of the integrated
single-file source on 2026-11-30.

**Not yet performed:** an independent local `lake build` of the modular
repository.

## Main theorem audit supplied by the user

```text
'CLSRelease.connected_35_site_counterexample'
depends on axioms: [propext, Classical.choice, Quot.sound]
```

The same user-supplied output reported the following principal
connectivity declarations with the same three foundational dependencies:

```text
'CLSConnectivity.support_generates'
'CLSConnectivity.subgroup_full'
'CLSConnectivity.mask_equation'
'CLSConnectivity.masked_mass'
'CLSConnectivity.denominator_support_generates'
```

The core declarations printed in the supplied output included:

```text
'CLSFourier.no_cls_injective_potential'
'CLSFourier.no_cls_unique_resonance'
'CLSFourier.no_finite_annihilator'
'CLSFourier.translated_series'
'CLSFourier.symbol_product_zero'
'CLSFourier.finite_symbol_analytic'
'CLSFourier.symbol_injective_zero'

'CLS35.absolutely_summable_infinite_range_counterexample'
'CLS35.denominator_summable'
'CLS35.denominator_l1_solution'
'CLSKernel.neumann_kernel_l1'
'CLS35.denominator_infinite_support'
'CLS35.physical_pointwise_counterexample'
'CLS35.denominator_hermitian'
'CLS35.denominator_unique'
'CLS35.denominator_decay'
'CLS35.denominator_parity'
'CLS35.full_space_eigenstate'
'CLS35.denominator_solution'
'CLS35.residual_all'
'CLS35.exact_support'
'CLS35.exact_support_card'

'CLSAudit.hermitian_injective_layer'
'CLSAudit.hermitian_difference_lock'
'CLSAudit.unique_resonant_layer'
'CLSAudit.layer_extremes_resonant'
'CLSAudit.convex_vertex_lock'
'CLSAudit.counterexample_polynomial'
'CLSAudit.unique_max_lock'
'CLSAudit.extremal_lock'
'NoCLS.no_compact_eigenstate'
```

In the supplied output, these declarations likewise had only
`propext`, `Classical.choice`, and `Quot.sound` in their axiom lists.
No `sorryAx` or project-specific axiom was shown.

## Meaning of the axiom list

The three reported dependencies are standard Lean/Mathlib foundations:

- `propext`: propositional extensionality;
- `Classical.choice`: classical choice;
- `Quot.sound`: soundness of quotient construction.

The main theorem does not depend on `sorryAx`, `admit`, or a
project-defined axiom according to the supplied audit.

## Linter messages

The user-provided compile output still contained linter notices such as:

- deprecated `if_pos` / `if_neg` simp lemmas;
- unused tactic focus `<;>`;
- unused `push_cast`, `ring`, or simp arguments.

These are code-cleanliness notices. They do not by themselves indicate an
unproved theorem. The supplied output contained no remaining unsolved
goals or compilation errors.

## Toolchain

The source history identifies Lean `4.37.0-rc1` as the target used for
the preceding compatibility work. The final online compile transcript
did not include `lean --version`, so the exact editor version should be
captured if a local build is later performed.

The project pins the intended toolchain and Mathlib release in
`lean-toolchain` and `lakefile.lean`. A generated `lake-manifest.json`
should be committed after a successful local `lake update` / `lake build`.

## Reproduction

Online:
1. Open https://live.lean-lang.org/.
2. Paste all of `CLS35-online.lean`.
3. Wait for the complete file to compile.
4. Check the main theorem's `#print axioms` output.
5. Confirm `sorryAx` is absent.

Local:
```bash
lake update
lake exe cache get
lake build
```

Windows PowerShell:
```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File .\scripts\verify.ps1
```

Do not change the version pin without rerunning the full build and
re-auditing the main theorem.
