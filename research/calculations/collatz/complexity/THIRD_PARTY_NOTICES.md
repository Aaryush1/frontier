# Third-party notices

## EvanOman/collatz-lean

`Collatz/ThirdParty/EvanOman/TwoLogBound.lean` is copied, with the changes listed in its header
(namespace renamed, unused declarations removed, proofs unchanged), from the file
`Collatz/Theory/EffectiveIrrationality.lean` of https://github.com/EvanOman/collatz-lean
(GitHub user `EvanOman`), commit `e7f1b6d32655d5ad95645935e9e2cba1e17658e3`. It is used under
the following license:

```
MIT License

Copyright (c) 2026 EvanOman

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

## Additional source and changes to the two-logarithm proof

The copy with unused sections removed and the renamed namespace came from
[Masahiko Hyuga’s project](https://github.com/visvirial/collatz-conjecture-lean/blob/main/Collatz/ThirdParty/EvanOman/TwoLogBound.lean).
The source before local changes had SHA-256
`772b5773a4634cd2c1460dd4d2d3bbc52d611b1d6458d2a6dd7262c1861f805d`.
See the separate [MIT license](Collatz/ThirdParty/HYUGA-LICENSE).
The local port changes the name of an induction alternative for Lean 4.33.1 and records the change in the header.

## Subspace-Theorems

The replay uses [Ralf Stephan’s Subspace-Theorems](https://github.com/rwst/Subspace-Theorems/tree/09835cb23557ae5ae0cf55a9c4ab9055f5d60338).
Copyright © 2026 Ralf Stephan and contributors. See the [Apache 2.0 license](SUBSPACE-LICENSE) and the copyright headers preserved in the source.

The [patch](lean-4.33.1.patch) is a local port to the older Lean and Mathlib versions pinned by Frontier. It adapts names and proof terms for absolute values, polynomial coefficients, inequalities, instances and tactics. It also renames the library’s S-integer predicate `Set.IsPrimitive` to `Set.IsSIntegralPrimitive` and similarly renames its characterization to avoid collision with an unrelated declaration in Formal Conjectures. The patch identifies each modified source and carries a change notice. Only the listed [source files](subspace-sources.sha256) are used.

A proof in `DiophantineApproximation/PlacesOverFinite.lean` backports the [Mathlib finite place calculation](https://github.com/leanprover-community/mathlib4/blob/5e0c4e5239cb0a2d86d68a884bf52cfd963fce22/Mathlib/NumberTheory/NumberField/Completion/FinitePlace.lean) by Fabrizio Barroero, copyright © 2024, also under Apache 2.0.
