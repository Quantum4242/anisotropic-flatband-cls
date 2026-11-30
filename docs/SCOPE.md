# Scope, interpretation, and limitations

## What the motivating article says

Mallick and Andreanov derive an anti-\(\mathcal{PT}\) constraint on the
hopping amplitudes. Together with Hermiticity it allows only odd
displacements in the field coordinate. The article states that its
construction works for arbitrary hopping range under the stated
symmetry-compatible setup, and later conjectures that the \(E=0\) flat
bands under consideration do not host compact localized states.

This repository studies a deliberately constructed odd real potential
with three zero-energy resonant layers \(z=0,\pm3\), and an
absolutely summable infinite-range hopping kernel.

## Exact claim supported by the Lean theorem

The integrated theorem proves the existence of a nonzero function on
\(\mathbb Z^2\) with exact 35-site support that satisfies the full
pointwise zero-energy eigen-equation. The same witness has an
absolutely summable, infinite-range, Hermitian hopping kernel whose
nonzero displacements generate all of \(\mathbb Z^2\), and the hopping
vanishes for even field-direction displacement.

This is stronger than a finite-support statement in a single
partially Fourier-transformed fiber: the wavefunction is finitely
supported in both real-space coordinates.

## How to phrase the relation to the conjecture

A careful description is:

> We give a fully formalized full-real-space compact zero-energy
> eigenstate in the broad anti-\(\mathcal{PT}\)-symmetric anisotropic
> model class. This challenges a blanket no-CLS conjecture over that
> structural class.

Avoid claiming that the particular Aubry–André, arctangent, or
polynomial examples studied numerically in the article have CLSs.
The construction uses a different, specially designed potential and
an infinite-range \(\ell^1\) hopping kernel.

The accompanying manuscript also derives the all-momentum zero-mode
statement: the partial Fourier transform of the compact state is a
nonzero eigenvector in every transverse-momentum fibre. Nonvanishing
is checked by a dominant central coefficient in the finite Fourier
polynomial at the resonant layer. This Fourier-fibre argument is
presented analytically in the paper; it is not part of the integrated
Lean theorem. The formalization does not establish band isolation or a
spectral gap.

## Eq. (12) at the special momentum

The article notes that in one example the hopping part of a
partially Fourier-transformed Hamiltonian vanishes at \(k=\pi\).
That is a property of one Bloch fiber. It is not the same as a
compactly supported eigenfunction in the complete lattice.

The present Lean theorem proves the latter directly: exact support
of size 35 in \(\mathbb Z^2\).

## Originality

The repository does not claim a literature-priority certification.
The finite-range extremal-support obstruction and the unique-resonance
no-CLS lemmas are included as supporting mathematical tools, not
presented as the principal original result.

The project is intended as a small reproducible GitHub artifact.
Further research or a journal submission is outside its default scope.
