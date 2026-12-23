# graph-conjectures

Proofs and counterexamples for a few conjectures (graph theory and one permutation counting problem), found by an AI that was told to burn tokens, and checked by
[Lean 4](https://lean-lang.org).

The human contribution to the mathematics consisted of messages like "ㄱㄱ" (Korean for "go go") and
"keep going until the tokens are gone". Everything else (choice of the problems, proofs, Lean code, notes) was
produced by Claude (Anthropic) on 22 and 23 December 2026. **No mathematician has reviewed any of this.** What stands behind
the results marked with ✅ is the Lean kernel, not a person.

## What is in here

| Statement | Status before | Here | Lean |
| --- | --- | --- | --- |
| **Bound 44** of Brankov, Hansen and Stevanović (2006): `μ ≤ max 2 + √(2((dᵢ−1)² + (dⱼ−1)² + mᵢmⱼ − dᵢdⱼ))` over the edges `ij`, for the largest Laplacian eigenvalue `μ` of a graph | open in June 2026 ([arXiv:2606.14550](https://arxiv.org/abs/2606.14550)); computer-assisted proof by J. J. Gebendorfer, submitted for review on 29 October 2026 (see below) | **independent proof** | ✅ `Bound44.bound44` |
| **Bound 46** of the same list: `μ ≤ max 2 + √(2(dᵢ²+dⱼ²) − 16dᵢdⱼ/(mᵢ+mⱼ) + 4)` | open in June 2026; computer-assisted proof by J. J. Gebendorfer, submitted for review on 4 November 2026 (see below) | **independent proof** | ✅ `Bound46.bound46` |
| **Row 36** of Table 1 of T. Cazenave, [arXiv:2611.03879](https://arxiv.org/abs/2611.03879): `rad ≤ R + max (√τᵥ)^(1/4)` with the Randić index `R` and `τᵥ = dᵥ/(n−dᵥ)` | listed there as a conjecture that resisted | **false**: the counterexamples are exactly the paths with an even number `n ≥ 681 837 570` of vertices | ✅ `Row36.counterexample`, `Row36.row36_iff` |
| **Row 11** of the same table: `rad ≤ 1 + R − log λ₁`, from the stronger `R ≥ rad + √Δ − 3/2` | listed there as a conjecture that resisted | **proved** | ✅ `RandicRadius.row11`, `RandicRadius.randic_ge_radius` |
| **Rows 2 and 3** of the same table: `λ₂ ≤ R − √(2/rad)` and `λ₂ ≤ R − √2/rad` for the second largest adjacency eigenvalue `λ₂`. For radius ≥ 2 they follow from `R ≥ λ₂ + 1`, which was known (see below); the new part is `R ≥ λ₂ + √2` for radius one | listed there as conjectures that resisted | **proved** | ✅ `LambdaTwo.row2`, `LambdaTwo.row3`, `LambdaTwo.lambda2_add_sqrt_two_le`, `LambdaTwo.lambda2_add_one_le` |
| **Row 40** of the same table: `LE ≥ 2(n − α)` for the Laplacian energy `LE` and the independence number `α` of a connected graph with `n` vertices | listed there as a conjecture that resisted | **false**: there is a counterexample with `3a` vertices for every `a ≥ 6`, so the smallest one here has 18 vertices; a graph on 63 vertices shows that even `LE ≥ 1.7(n − α)` is false | ✅ `LaplacianEnergy.row40_false`, `LaplacianEnergy.seventeen_tenths_false` |
| `R ≥ diam/2 + √Δ − 1` for connected graphs with maximum degree `Δ` (equality for stars and paths); **row 22** of the table, `diam ≤ 2R − log λ₁`, follows | a proof of row 22 **had already been posted by others** (see below); the inequality with `√Δ` was not found in the sources that were checked | **proved** | ✅ `RandicRadius.randic_ge_dist`, `RandicRadius.row22` |
| **Conjectures 7.1 and 7.2** of Tamura, Palacios and Petojević, [arXiv:2612.03860](https://arxiv.org/abs/2612.03860): among all trees with `n` vertices the path maximises the hitting time asymmetry index | **already proved by others** (see below) | another proof | ✅ `TreePath.conjecture_7_1_iff`, `TreePath.conjecture_7_2` |
| **Challenge 1** of Spahn and Zeilberger, [arXiv:2211.02550](https://arxiv.org/abs/2211.02550) (no graphs this time): the number of permutations with `π(i+2) ≠ π(i)+2` for all `i` ([OEIS A189281](https://oeis.org/A189281)) satisfies the recurrence of order 8 and degree 11 that Kauers and Koutschan had guessed | **already proved by C. Davis** in November 2026, with a Lean proof (see below) | another proof, by a different route to the same closed formula | ✅ `Perm22.recurrence`, `Perm22.count_even`, `Perm22.count_odd` |
| **Rows 1 and 24** of Cazenave's table | proofs **had already been posted by others** (see below) | another proof in `notes/second_eigenvalue.pdf` | no |

"Status before" is what searches on 22 and 23 December 2026 showed. For rows 2, 3, 11, 36 and 40 no earlier solution turned up, and for Bounds 44 and 46 no
earlier *Lean* proof, but the searches were not exhaustive (the first ones missed Gebendorfer's proof of Bound 46). If you
know an earlier one, please open an issue.

## Checking the proofs

```
lake exe cache get
lake build
```

(Lean 4.37.1 and Mathlib 4.37.1 are fetched by [elan](https://github.com/leanprover/elan) and Lake.) At the end of each main file
`#print axioms` shows the axioms that were used: only the standard ones, `propext`, `Classical.choice` and `Quot.sound`. There is
no `sorry` and no `native_decide`; the finite computations in the proofs of Bounds 44 and 46, of rows 2, 3 and 40 and of the first values of A189281 run in the kernel (`decide +kernel`).
The compiled proofs were also accepted by `leanchecker` and by the independent checker [nanoda](https://github.com/ammkrn/nanoda_lib).

Lean only guarantees that the *stated* theorems are true. Whether they say what the papers say has to be checked by reading
the statements:

* `GraphConjectures/Bound44/Main.lean` and `GraphConjectures/Bound46/Main.lean`: `avgDeg`, `W`, `bound44`, `bound46`. For every finite simple graph with an edge
  and every eigenvalue `μ` of Mathlib's `SimpleGraph.lapMatrix` there is an edge `ij` with `0 ≤ W i j` and `μ ≤ 2 + √(W i j)`; each file has its own `W`.
* `GraphConjectures/Basic.lean`, `GraphConjectures/Row36.lean` and `GraphConjectures/Row36Iff.lean`: `randic`, `temperature`, `counterexample`, `row36_false`,
  `row36_iff`. For `m ≥ 340 918 785` the path with `2m` vertices is connected and `R + (√τᵥ)^(1/4) < rad` for *every* vertex `v`; no other connected graph
  with at least two vertices has this property.
* `GraphConjectures/RandicRadius/Main.lean`: `randic_ge_radius`, `randic_ge_dist`, `row11`, `row22`, `radius_lt_randic`. For every connected graph with at least two
  vertices and every vertex `x`: `rad + √dₓ − 3/2 ≤ R` and `d(a,b)/2 + √dₓ − 1 ≤ R`; rows 11 and 22 hold for every positive eigenvalue of Mathlib's `SimpleGraph.adjMatrix`.
* `GraphConjectures/LambdaTwo/Main.lean`: `row2`, `row3`, `lambda2_add_sqrt_two_le`, `lambda2_add_one_le`, `lambda2_spec`. For every connected graph with at least two vertices
  the two rows hold, where `λ₂` (`LambdaTwo.lambda2` in `Graph.lean`) is the entry with index 1 of Mathlib's decreasing list of eigenvalues of `SimpleGraph.adjMatrix`, counted with multiplicity.
* `GraphConjectures/LaplacianEnergy/Energy.lean`, `Row40.lean` and `LinesGraph.lean`: `avgDeg`, `lapEnergy`, `graph`, `row40_false`, `conjecture_false`, `seventeen_tenths_false`. For
  every natural number `b` and `a = b + 6` the graph `graph b` is connected, has `3a` vertices and independence number `a` (Mathlib's `SimpleGraph.indepNum`), and
  `lapEnergy (graph b) < 2(n − α)`.
* `GraphConjectures/Perm22/Count.lean` and `Theorem.lean`: `count`, `recurrence`. For every natural number `n`, `count n` is the number of permutations `π` of `Fin n` such that
  `π j ≠ π i + 2` whenever `j = i + 2`, and the recurrence is written out with all its integer coefficients.
* `GraphConjectures/TreePath/Main.lean` and `Unique.lean`: `Tr`, `spread`, `IsHittingTime`, `conjecture_7_2`, `conjecture_7_1_iff`. Hitting times are
  defined by their linear equations `H v v = 0`, `H u v = 1 + average of H w v over the neighbours w of u`.

## Notes

Human-readable versions of the proofs:

* `notes/bound44.pdf` (7 pages), the proof that was formalised; the 71 polynomial inequalities behind it were found by linear programming, and
  their certificates are written out in `GraphConjectures/Bound44/Poly*.lean`,
* `notes/bound46.pdf` (4 pages), the proof that was formalised,
* `notes/tree_path.pdf` (4 pages), the proof that was formalised,
* `notes/randic_radius.pdf` (7 pages), rows 11, 22 and 36, the proof that was formalised,
* `notes/second_eigenvalue_radius.pdf` (5 pages), rows 2 and 3, the proof that was formalised; the 14 sum-of-squares certificates behind it were found by semidefinite
  programming and are written out in `GraphConjectures/LambdaTwo/Cell*.lean`,
* `notes/laplacian_energy.pdf` (3 pages), row 40: the counterexamples with a proof that can be checked by hand in a few minutes, and the inequality `LE ≥ n − α`, which remains true
  (it follows from a theorem of H. Kumar and S. Pragada, [arXiv:2607.19817](https://arxiv.org/abs/2607.19817); this part is not in Lean),
* `notes/permutation_recurrence.pdf` (3 pages), the recurrence for A189281, the proof that was formalised,
* `notes/second_eigenvalue.pdf`: rows 1 and 24, *not* verified in Lean.

## Earlier work by others

* Bounds 44 and 46: Jonas J. Gebendorfer, *A Signless-Laplacian Bound from Edge Degree Moments* (29 October 2026) and *A Degree-Moment Bound for the Signless Laplacian: A
  Computer-Assisted Proof of Bound 46* (4 November 2026), attached to the issues [#7282](https://github.com/google-deepmind/formal-conjectures/issues/7282) and
  [#7808](https://github.com/google-deepmind/formal-conjectures/issues/7808) of formal-conjectures. Written proofs with exact certificates checked by Python programs, submitted for
  review, not formalised in a proof assistant. He came first. His manuscripts were found only after the proofs here were finished and were not used.
* `R ≥ λ₂ + 1` for connected graphs (conjecture #643 of Cazenave's list, needed for rows 2 and 3): proved by R. Maskrey (note of 21 November 2026, cited in
  [arXiv:2611.03879](https://arxiv.org/abs/2611.03879)); a Lean proof was announced by [Nullius Labs](https://nulliuslabs.com/results/randic-lambda2-plus-one/). It rests on
  Y. Liu, Q. Tang, S. Zhang, *The positive and negative square-energy conjecture*, [arXiv:2607.18031](https://arxiv.org/abs/2607.18031), who have their own Lean proof of their main theorem.
  `LambdaTwo/SquareEnergy.lean` formalises the proof of their Theorem 2.1 again, so that nothing has to be assumed here.
* Recurrence for A189281: C. Davis, [solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/kauers-koutschan-recurrence), proof of 21 November 2026 and Lean proof
  of 26 November 2026, also for the equivalent recurrence of order 13. He came first, with the same closed formula. His proof was found only after the one here was finished and was not used. Spahn and
  Zeilberger promised a donation to the OEIS for the first proof; nothing here is a claim to it.
* Tree path conjectures: *Paths maximize all extreme transmission-sum differences in trees*, Zenodo 25027836;
  R. Zhang, *Extreme transmission differences and hitting-time asymmetry in trees*, [doi:10.5281/zenodo.25422083](https://doi.org/10.5281/zenodo.25422083); a Lean proof of
  Conjecture 7.2 in [the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing). They came first.
* Rows 1 and 24 of Cazenave's table: Zenodo records 25125447 and 25121224, 12 December 2026. They came first, too.
* Row 22 (`diam ≤ 2R − log λ₁`): Zenodo 25144150, 13 December 2026. First again.
* The four Zenodo records 25027836, 25125447, 25121224 and 25144150 were known here only from their public descriptions. On 23 December 2026 their pages said that Zenodo had removed them on
  18 December 2026 (stated reason: spam), so the proofs in them can no longer be looked at. The same holds for record 25122428 on `R − λ₂` for graphs of fixed radius; the summary that search
  engines still show only mentions radius at least two.
* `R ≥ rad` for all connected graphs except even paths: A. Ilić, [arXiv:2612.21083](https://arxiv.org/abs/2612.21083) (December 2026). `RandicRadius.radius_lt_randic` is another proof of the main case.

## 한국어 요약

토큰을 태우려고 AI(Claude)한테 "ㄱㄱ"만 했더니 나온 결과물입니다. 문제 고르기, 증명, Lean 코드, 문서까지 전부 AI가 썼고, 수학자가 검토한 적은 없습니다.

* **44번, 46번 추측** (Brankov–Hansen–Stevanović, 2006): 증명, Lean 검증 완료. 단, Jonas J. Gebendorfer가 먼저 컴퓨터 보조 증명을 냈습니다(44번 2026-10-29, 46번 2026-11-04, 파이썬 검증, 검토 대기 중).
  여기 있는 건 그걸 모르는 상태에서 따로 찾은 증명이고, Lean으로 검증된 증명은 찾아본 범위에서는 다른 게 없었습니다.
* **36번 추측** (Cazenave 표 1): 틀렸음, Lean 검증 완료. 꼭짓점 수가 짝수이고 681,837,570개 이상인 경로가 반례이고, 그 밖의 반례는 없습니다.
* **11번 추측** (Cazenave 표 1): 증명, Lean 검증 완료
* **2번, 3번 추측** (Cazenave 표 1): 증명, Lean 검증 완료. 반지름이 2 이상이면 이미 알려진 정리(`R ≥ λ₂ + 1`, R. Maskrey)에서 바로 나오고, 새로 증명한 부분은 반지름이 1인 경우(`R ≥ λ₂ + √2`)입니다.
  알려진 정리까지 전부 Lean으로 옮겼기 때문에 가정으로 남겨 둔 것은 없습니다.
* **40번 추측** (Cazenave 표 1): 틀렸음, Lean 검증 완료. 가장 작은 반례는 꼭짓점 18개짜리이고(찾아본 범위에서), 6 이상인 모든 `a`에 대해 꼭짓점 `3a`개짜리 반례가 있습니다. 손으로 확인할 수 있는 짧은 증명은 `notes/laplacian_energy.pdf`에 있습니다.
* **트리 경로 추측** (Tamura–Palacios–Petojević): 다른 사람들이 먼저 증명했습니다. 여기 있는 건 다른 방식의 증명이고 Lean 검증 완료입니다.
* **스판·자일버거 챌린지 1번** (`π(i+2) ≠ π(i)+2`인 순열 세기, OEIS A189281): 증명, Lean 검증 완료. 단, C. Davis가 2026-11-21에 먼저 증명했고 11-26에 Lean 증명도 냈습니다. 여기 있는 건 그걸 모르는 상태에서
  다른 방법으로 찾은 증명이고(최종 공식은 같음), 첫 증명에 걸린 OEIS 기부금은 이쪽 몫이 아닙니다.
* **1번, 22번, 24번** (Cazenave 표 1): 역시 다른 사람들이 먼저 증명을 올렸습니다. 다만 그 Zenodo 기록들은 2026-12-18에 Zenodo가 삭제해서(사유: 스팸) 지금은 내용을 확인할 수 없습니다.

## Licence

Apache 2.0, like Mathlib (see `LICENSE`).
