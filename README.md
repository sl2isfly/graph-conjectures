# graph-conjectures

Proofs and counterexamples for a few conjectures in graph theory, found by an AI that was told to burn tokens, and checked by
[Lean 4](https://lean-lang.org).

The human contribution to the mathematics consisted of messages like "ㄱㄱ" (Korean for "go go") and
"keep going until the tokens are gone". Everything else (choice of the problems, proofs, Lean code, notes) was
produced by Claude (Anthropic) on 22 and 23 December 2026. **No mathematician has reviewed any of this.** What stands behind
the results marked with ✅ is the Lean kernel, not a person.

## What is in here

| Statement | Status before | Here | Lean |
| --- | --- | --- | --- |
| **Row 36** of Table 1 of T. Cazenave, [arXiv:2611.03879](https://arxiv.org/abs/2611.03879): `rad ≤ R + max (√τᵥ)^(1/4)` with the Randić index `R` and `τᵥ = dᵥ/(n−dᵥ)` | listed there as a conjecture that resisted | **false**: the counterexamples are exactly the paths with an even number `n ≥ 681 837 570` of vertices | ✅ `Row36.counterexample`, `Row36.row36_iff` |
| **Row 11** of the same table: `rad ≤ 1 + R − log λ₁`, from the stronger `R ≥ rad + √Δ − 3/2` | listed there as a conjecture that resisted | **proved** | ✅ `RandicRadius.row11`, `RandicRadius.randic_ge_radius` |
| **Rows 2 and 3** of the same table: `λ₂ ≤ R − √(2/rad)` and `λ₂ ≤ R − √2/rad` for the second largest adjacency eigenvalue `λ₂`. For radius ≥ 2 they follow from `R ≥ λ₂ + 1`, which was known (see below); the new part is `R ≥ λ₂ + √2` for radius one | listed there as conjectures that resisted | **proved** | ✅ `LambdaTwo.row2`, `LambdaTwo.row3`, `LambdaTwo.lambda2_add_sqrt_two_le`, `LambdaTwo.lambda2_add_one_le` |
| **Row 40** of the same table: `LE ≥ 2(n − α)` for the Laplacian energy `LE` and the independence number `α` of a connected graph with `n` vertices | listed there as a conjecture that resisted | **false**: there is a counterexample with `3a` vertices for every `a ≥ 6`, so the smallest one here has 18 vertices; a graph on 63 vertices shows that even `LE ≥ 1.7(n − α)` is false | ✅ `LaplacianEnergy.row40_false`, `LaplacianEnergy.seventeen_tenths_false` |
| `R ≥ diam/2 + √Δ − 1` for connected graphs with maximum degree `Δ` (equality for stars and paths) | not found in the sources that were checked | **proved** | ✅ `RandicRadius.randic_ge_dist` |

"Status before" is what searches on 22 and 23 December 2026 showed. No earlier solution turned up, but the searches were not exhaustive. If you know an
earlier one, please open an issue.

## Checking the proofs

```
lake exe cache get
lake build
```

(Lean 4.37.1 and Mathlib 4.37.1 are fetched by [elan](https://github.com/leanprover/elan) and Lake.) At the end of each main file
`#print axioms` shows the axioms that were used: only the standard ones, `propext`, `Classical.choice` and `Quot.sound`. There is
no `sorry` and no `native_decide`; the finite computations in the proofs of rows 2, 3 and 40 run in the kernel (`decide +kernel`).
The compiled proofs were also accepted by `leanchecker` and by the independent checker [nanoda](https://github.com/ammkrn/nanoda_lib).

Lean only guarantees that the *stated* theorems are true. Whether they say what the papers say has to be checked by reading
the statements:

* `GraphConjectures/Basic.lean`, `GraphConjectures/Row36.lean` and `GraphConjectures/Row36Iff.lean`: `randic`, `temperature`, `counterexample`, `row36_false`,
  `row36_iff`. For `m ≥ 340 918 785` the path with `2m` vertices is connected and `R + (√τᵥ)^(1/4) < rad` for *every* vertex `v`; no other connected graph
  with at least two vertices has this property.
* `GraphConjectures/RandicRadius/Main.lean`: `randic_ge_radius`, `randic_ge_dist`, `row11`, `radius_lt_randic`. For every connected graph with at least two
  vertices and every vertex `x`: `rad + √dₓ − 3/2 ≤ R` and `d(a,b)/2 + √dₓ − 1 ≤ R`; row 11 holds for every positive eigenvalue of Mathlib's `SimpleGraph.adjMatrix`.
* `GraphConjectures/LambdaTwo/Main.lean`: `row2`, `row3`, `lambda2_add_sqrt_two_le`, `lambda2_add_one_le`, `lambda2_spec`. For every connected graph with at least two vertices
  the two rows hold, where `λ₂` (`LambdaTwo.lambda2` in `Graph.lean`) is the entry with index 1 of Mathlib's decreasing list of eigenvalues of `SimpleGraph.adjMatrix`, counted with multiplicity.
* `GraphConjectures/LaplacianEnergy/Energy.lean`, `Row40.lean` and `LinesGraph.lean`: `avgDeg`, `lapEnergy`, `graph`, `row40_false`, `conjecture_false`, `seventeen_tenths_false`. For
  every natural number `b` and `a = b + 6` the graph `graph b` is connected, has `3a` vertices and independence number `a` (Mathlib's `SimpleGraph.indepNum`), and
  `lapEnergy (graph b) < 2(n − α)`.

## Notes

Human-readable versions of the proofs:

* `notes/randic_radius.pdf` (7 pages), rows 11 and 36, the proof that was formalised,
* `notes/second_eigenvalue_radius.pdf` (5 pages), rows 2 and 3, the proof that was formalised; the 14 sum-of-squares certificates behind it were found by semidefinite
  programming and are written out in `GraphConjectures/LambdaTwo/Cell*.lean`,
* `notes/laplacian_energy.pdf` (3 pages), row 40: the counterexamples with a proof that can be checked by hand in a few minutes, and the inequality `LE ≥ n − α`, which remains true
  (it follows from a theorem of H. Kumar and S. Pragada, [arXiv:2607.19817](https://arxiv.org/abs/2607.19817); this part is not in Lean).

## Earlier work by others

* `R ≥ λ₂ + 1` for connected graphs (conjecture #643 of Cazenave's list, needed for rows 2 and 3): proved by R. Maskrey (note of 21 November 2026, cited in
  [arXiv:2611.03879](https://arxiv.org/abs/2611.03879)); a Lean proof was announced by [Nullius Labs](https://nulliuslabs.com/results/randic-lambda2-plus-one/). It rests on
  Y. Liu, Q. Tang, S. Zhang, *The positive and negative square-energy conjecture*, [arXiv:2607.18031](https://arxiv.org/abs/2607.18031), who have their own Lean proof of their main theorem.
  `LambdaTwo/SquareEnergy.lean` formalises the proof of their Theorem 2.1 again, so that nothing has to be assumed here.
* Zenodo record 25122428 on `R − λ₂` for graphs of fixed radius: on 23 December 2026 its page said that Zenodo had removed it on 18 December 2026 (stated reason: spam), so it can no
  longer be looked at. The summary that search engines still show only mentions radius at least two.
* `R ≥ rad` for all connected graphs except even paths: A. Ilić, [arXiv:2612.21083](https://arxiv.org/abs/2612.21083) (December 2026). `RandicRadius.radius_lt_randic` is another proof of the main case.

## 한국어 요약

토큰을 태우려고 AI(Claude)한테 "ㄱㄱ"만 했더니 나온 결과물입니다. 문제 고르기, 증명, Lean 코드, 문서까지 전부 AI가 썼고, 수학자가 검토한 적은 없습니다.

* **36번 추측** (Cazenave 표 1): 틀렸음, Lean 검증 완료. 꼭짓점 수가 짝수이고 681,837,570개 이상인 경로가 반례이고, 그 밖의 반례는 없습니다.
* **11번 추측** (Cazenave 표 1): 증명, Lean 검증 완료
* **2번, 3번 추측** (Cazenave 표 1): 증명, Lean 검증 완료. 반지름이 2 이상이면 이미 알려진 정리(`R ≥ λ₂ + 1`, R. Maskrey)에서 바로 나오고, 새로 증명한 부분은 반지름이 1인 경우(`R ≥ λ₂ + √2`)입니다.
  알려진 정리까지 전부 Lean으로 옮겼기 때문에 가정으로 남겨 둔 것은 없습니다.
* **40번 추측** (Cazenave 표 1): 틀렸음, Lean 검증 완료. 가장 작은 반례는 꼭짓점 18개짜리이고(찾아본 범위에서), 6 이상인 모든 `a`에 대해 꼭짓점 `3a`개짜리 반례가 있습니다. 손으로 확인할 수 있는 짧은 증명은 `notes/laplacian_energy.pdf`에 있습니다.

## Licence

Apache 2.0, like Mathlib (see `LICENSE`).
