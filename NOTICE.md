# Attribution and provenance

K. Hübner, *Critical Casimir forces in three-dimensional Ising films* (2026). [ORCID](https://orcid.org/0009-0001-6425-9527).

K. Hübner directed the project. OpenAI Codex was used extensively to develop arguments, search for prior work, draft and revise the text, implement Lean proofs and run internal checks. This manuscript is primarily AI-generated. Internal checks do not constitute independent peer review.

The manuscript adapts the layout and develops arguments of K. Hübner's [critical winding preprint](https://hexagonmath.org/2612.09449v1) under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The separate film forces, their comparison and the proof of convergence are the subject of this manuscript. The references and Sections 2, 4 and 5 describe the mathematical inputs.

[Audit.lean](Lean/Audit.lean) and [Replay.lean](Lean/Replay.lean) adapt the [winding utilities](https://github.com/huebner21/ising-critical-winding/tree/214aee419466d72ae6c708195bfbd778b1b3da38/Lean) to the Casimir module hierarchy and its theorem names. The winding utilities themselves adapt the [interval utilities](https://github.com/huebner21/ising-field-intervals/tree/d6be57c8d570f378dc601b4398b5e2a2fa5e4071/Lean). Copyright 2026 K. Hübner. These sources are distributed under the [Apache License 2.0](LICENSES/Apache-2.0.txt). Lean, mathlib and other installed dependencies retain their own terms. Their sources and build products are excluded.

The manuscript, original figures and explanatory text are available under CC BY 4.0. See [licensing and reuse](LICENSE.md).
