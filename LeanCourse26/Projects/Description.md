# Project Description: Differentiability of the Quotient Map

Project participants: Jinghao Xu and Theodor Müller.

The main file of this project is
[Quotient_mk_isMDiff.lean](QuotientManifolds/Quotient_mk_isMDiff.lean).
It contains our proof that the canonical projection from a manifold to its quotient
by a free, properly discontinuous group action is `C^n`, provided that each group
element acts by a `C^n` map and the standing topological assumptions hold. Our setting is based on the formalization by Michael Rothgang et. al.,
see the main results in [Quotient_original.lean](QuotientManifolds/References/Quotient_original.lean), showing that the quotient space has already been able to have a `C^n` manifold structure.

The main theorem is `MulAction.orbitRel.Quotient.quotient_mkisMDiff`.
It establishes `ContMDiff I I n (q M G)`, where `q M G` sends a point to its orbit
in `orbitRel.Quotient G M`. The proof uses local inverses of the quotient map and
shows that, in local coordinates near each point, the projection agrees with a
coordinate expression of the action of a suitable group element. Its `C^n`
regularity then follows from `ContMDiffConstSMul`.

The [References](QuotientManifolds/References/) directory contains background
material and supporting Lean files. See the [reference overview](QuotientManifolds/References/README.md)
for details about these sources.
