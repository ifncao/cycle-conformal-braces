# Cycle-Conformal Braces Are Complete Bipartite

**Yifan Cao**

Every finite simple cycle-conformal bipartite brace is complete bipartite. This resolves Conjectures 1.4 and 1.5 in [Gorsky and Kuske's preprint](https://arxiv.org/abs/2602.07331v1).

- [Read the preprint](preprint/gorsky_kuske_braces.pdf)
- [Proof and analysis](PROOF_AND_ANALYSIS.md)
- [Lean classification](lean/GorskyKuske/Classification.lean)
- [Axiom audit](lean/AXIOM_AUDIT_OUTPUT.txt)

## Reproduce the Lean verification

With the pinned Lean 4.36.0 toolchain available through Elan, run the following.

```sh
cd lean
lake build
lake env leanchecker --fresh GorskyKuske
python3 check_axioms.py
```

The necessity direction uses two axioms corresponding to consequences of Watkins–Mesner Theorems 1 and 2. The converse uses only Lean's standard axioms. The audit covers 87 declarations, including 67 that use only standard Lean axioms.

## Run the finite checks

From the repository root, run the following with Python 3.10 or newer and NetworkX installed.

```sh
python3 verify_gorsky_kuske.py
python3 verify_extensions.py
```

## Build the preprint

```sh
cd preprint
pdflatex -halt-on-error gorsky_kuske_braces.tex
pdflatex -halt-on-error gorsky_kuske_braces.tex
```
