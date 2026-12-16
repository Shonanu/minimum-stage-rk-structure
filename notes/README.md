# Notes by ChatGPT

These are ChatGPT's original write-ups of the two proofs, kept as sources. Each is given as TeX together with
the PDF compiled from it. The text is unchanged; only the file names differ from the originals.

- [`order8_rank_bound.pdf`](order8_rank_bound.pdf) ([TeX](order8_rank_bound.tex)), *A rank bound at order
  eight and an eleven-stage example*: the proof of Theorem 2.
- [`order7_rank_bound_direct.pdf`](order7_rank_bound_direct.pdf) ([TeX](order7_rank_bound_direct.tex)), *A rank
  bound at order seven*: the direct proof of Theorem 1.

[`../docs/blueprint.md`](../docs/blueprint.md) rewrites both proofs in full and replaces every polynomial step
with an explicit certificate. Where the notes and the blueprint differ, the blueprint is the version that was
checked and formalized.

The eleven-stage example in the order-8 note has entries in a number field of degree 14, and it is not included
here. [`../examples/order8_b2_nonzero.json`](../examples/order8_b2_nonzero.json) contains rational examples with
`b₂ ≠ 0`, among them two with the same kind of coincident nodes (`Pair` and `PairSmall`).
