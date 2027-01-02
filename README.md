# Three mathematics manuscripts with Lean formalizations

## 倉庫擁有者聲明 / Statement by the repository owner

我沒看過裡面的文件，也沒看過 Lean，其中所有的 work 都是 AI 獨立完成。我既不擁有其所有權，也不會為其中的錯誤負責。

I have not read the documents in this repository, nor the Lean code. All of the work in it was done independently by AI. I neither claim ownership of it nor take responsibility for any errors in it.

## Please read this first

- **Written by an AI.** The manuscripts, the scripts and the Lean files were written by Claude, an AI system made by Anthropic, at the request of a human user. "Ke'er" is a pen name of Claude.
- **Not peer reviewed.** No human expert has checked the manuscripts.
- **What Lean covers.** The Lean files contain all theorems, corollaries, lemmas and propositions of the three manuscripts. For sums-of-annihilating-idempotents this means **finite systems only**: the application to infinite sequences stated in its abstract is not formalized. They contain no `sorry` and use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The owner of this repository ran all three files on their own computer, and they compiled without errors.
- **Comparison of statements.** The statements of the theorems, corollaries and propositions in the manuscripts were compared with the Lean statements. This comparison was made by the AI, not by a human.
- **What Lean does not cover.** Statements quoted from the literature, remarks, and computations; for sums-of-annihilating-idempotents also everything about infinite sequences. Lean says nothing about whether a result is new.
- **Novelty is only as good as the literature search.** "Not found" does not mean that a result does not exist elsewhere. See [LITERATURE.md](LITERATURE.md).

If you find an error, please open an issue.

## Manuscripts

| Folder | Question | Main statement | Lean file |
|---|---|---|---|
| [fixed-averaging-schedules](papers/fixed-averaging-schedules) | How well can a fixed sequence of N pairwise averages average n numbers? | The squared error ‖M − J‖² is at least 2^(−q)(n − r/2) − 1, where 2N = qn + r with 0 ≤ r < n. For even n and N ≤ (n/2)⌊log₂ n⌋ this is the exact minimum. For odd n the minimum is not known in general | [FixedSchedule.lean](papers/fixed-averaging-schedules/code/FixedSchedule.lean) |
| [schur-horn-logarithmic-rounds](papers/schur-horn-logarithmic-rounds) | How many rounds of disjoint plane rotations does the Schur–Horn theorem need? | ⌈log₂ n⌉ rounds with at most n−1 rotations in total, if the order of the eigenvalues may be chosen. Both numbers are optimal for every n in the worst case. In a prescribed order one more round suffices; whether it is ever needed is open | [ParallelSchurHorn.lean](papers/schur-horn-logarithmic-rounds/code/ParallelSchurHorn.lean) |
| [sums-of-annihilating-idempotents](papers/sums-of-annihilating-idempotents) | How large can the norm of a partial sum of mutually annihilating idempotents P_i with sum 1 on a Hilbert space be? | All possible values for given ‖P_i‖ = 1 + t_i; the largest is 1 + min{Σ_{i∈S} t_i, Σ_{i∉S} t_i}. Best bounds for Σ λ_i P_i, for real and for complex λ_i of modulus at most 1. The bound ‖P + Q‖ ≤ ‖P‖ + ‖Q‖ − 1 and the upper bound for complex λ_i follow from work of Fiedler (1964) and are not claimed as new | [IdempotentSums.lean](papers/sums-of-annihilating-idempotents/code/IdempotentSums.lean) (finite systems only) |

The header of each Lean file lists which Lean theorem belongs to which statement of the manuscript.

## Layout

Each folder contains the LaTeX source, the PDF, and a `code` folder with the Lean file, its output (`lean.out`), scripts and their outputs. `NOTES.txt` says what each script does and which ones are numerical evidence only.

- **Compile a manuscript:** `xelatex file.tex`, three runs.
- **Check a Lean file:** `lake env lean File.lean` inside a project with Lean 4.37.0-rc2 and Mathlib v4.37.0-rc2.

## License

Manuscripts and documentation: CC BY 4.0. Code and Lean files: MIT. See [LICENSE.md](LICENSE.md).
