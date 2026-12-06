# Quotient manifold references

Offline snapshots of the supplied sources and selected supporting files, retrieved on 2026-12-06.
All files are kept in this directory for convenient browsing. Their original upstream paths,
exact commits, and Git blob hashes are recorded in [sources.json](sources.json).
The Lean source text and copyright notices are preserved unchanged.

## Main sources

The reference routes below are labeled A, B, and C. They remain in one flat directory;
PR-numbered filenames distinguish their origins, while sources.json records exact upstream paths.

| Route | Upstream source | Local entry point | Role |
| --- | --- | --- | --- |
| A | Original commit `9da60c2` | [Quotient-original.lean](Quotient-original.lean) | Direct chart-transition proof. |
| B | [PR #46414](https://github.com/leanprover-community/mathlib4/pull/46414) | [PR-46414.md](PR-46414.md) | General manifold construction using a local homeomorphism. |
| C | [PR #40727](https://github.com/leanprover-community/mathlib4/pull/40727) | [PR-40727.md](PR-40727.md) | Applies route B to a free, properly discontinuous smooth action. |

| Local file | Purpose |
| --- | --- |
| [Quotient-original.lean](Quotient-original.lean) | The supplied version: local sections, transition maps, and the quotient manifold instance. |
| [ContMDiffTransitions.lean](ContMDiffTransitions.lean) | PR #46414: smooth transitions along fibers and manifold structures induced by local homeomorphisms. |
| [Quotient-pr46414.lean](Quotient-pr46414.lean) | PR #46414: the quotient charted space and `MulAction.contMDiffTransitions_quotientMk`. |
| [PR-46414.md](PR-46414.md) | Original PR description and discussion snapshot. |
| [Quotient-pr40727.lean](Quotient-pr40727.lean) | PR #40727: the quotient manifold instance using the local-homeomorphism theorem. |
| [PR-40727.md](PR-40727.md) | Original PR description, source/version details, and Bors merge confirmation. |

The original file comes from [this upstream source](https://github.com/pepamontero/mathlib4/blob/9da60c2df334c05bcf3b745a17854c9404bb0518/Mathlib/Geometry/Manifold/Instances/Quotient.lean),
pinned to commit `9da60c2df334c05bcf3b745a17854c9404bb0518`.
It directly proves that quotient chart transitions locally agree with group actions,
culminating in `MulAction.isManifold_quotient_of_contMDiffConstSMul`.

The [PR #46414](https://github.com/leanprover-community/mathlib4/pull/46414) files are pinned to
head commit `95bfc71a4d9c3975452d172a67e3f92a79ae2746` in `pepamontero/mathlib4`.
This approach factors out the general `ContMDiffTransitions` condition and proves
`IsLocalHomeomorph.isManifold_of_rightInverse` and `IsLocalHomeomorph.isManifold`.
Its Quotient file does not contain the final quotient manifold instance found in the
original version. The three manifold Quotient files represent different versions and should be read separately.

PR #40727 is pinned to head `e5d83ac36a621e1e409df096f726bb3be7f1a648`
in `pepamontero/mathlib4`. It depends on PR #46414, despite having a lower PR number.
Its final manifold instance is anonymous at this head; the named instance mentioned in its
module documentation should not be assumed to be the declaration's explicit name.

## Supporting files

These files are also pinned to the PR head above.

| Local file | What to look for |
| --- | --- |
| [CoveringQuotient.lean](CoveringQuotient.lean) | Why free, properly discontinuous actions give quotient covering maps and local homeomorphisms. |
| [ChartedSpace.lean](ChartedSpace.lean) | `ChartedSpace`, `chartAt`, and `IsLocalHomeomorph.chartedSpaceOfRightInverse`. |
| [SMul.lean](SMul.lean) | `ContMDiffConstSMul`, `contMDiff_const_smul`, and `Diffeomorph.smul`. |

Suggested reading order: CoveringQuotient → ChartedSpace → ContMDiffTransitions →
Quotient-pr46414 → Quotient-pr40727. Read Quotient-original separately to compare the direct proof.
Supporting files in this collection are pinned to PR #46414, not to PR #40727.
Only selected core files are included, rather than the full mathlib dependency tree.

## Layout and course compatibility

For reference browsing, reproducing the upstream folder hierarchy is unnecessary.
Descriptive filenames distinguish the three manifold Quotient versions from the topology
Quotient file; the manifest preserves their original paths for accurate citation.

This is a reference collection, not a standalone Lean package.
Renaming the local files does not rewrite their `import Mathlib.…` statements:
those still resolve to the course's installed mathlib, not these adjacent snapshots.

The course uses Lean `v4.35.0-rc3` and mathlib commit
`c55e6e786f49471c72fbddbec5415808896aec1e`.
At the time of collection, the installed dependency already contained
`MulAction.instChartedSpaceQuotient` and the relevant covering-map results,
but lacked `Mathlib/Geometry/Manifold/ContMDiffTransitions.lean` and
`isManifold_quotient_of_contMDiffConstSMul` in its manifold Quotient file.
These snapshots therefore do not imply that the newer results compile in the course environment.
The course toolchain, Lake configuration, installed mathlib, and imports were not changed.

## Provenance and license

[sources.json](sources.json) records each source's repository, original path, pinned commit,
and Git blob SHA for integrity checks. The upstream [Apache 2.0 license](LICENSE) is included.
Cite the relevant upstream sources in the project's Description.md when using their results,
proofs, or ideas. This English index was prepared with AI assistance; the Lean sources
were copied from upstream without AI-generated changes.
