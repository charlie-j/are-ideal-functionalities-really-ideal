This repository contains all the example from the paper "Are ideal
functionalities really ideal?" - M. Arapinis, V. Cortier, H. de
Groote, C. Jacomme, S. Kremer.

Each green tick from the Table 1 of the paper corresponds to one file
in this folder, which contains a Squirrel model and the proof. For each
model, some comments indicate which part of the file models the
protocol, which parts are proof lemmas, and the final security theorem
is at the end of the file.

The user documentation and installation instruction for Squirrel can
be found at https://squirrel-prover.github.io. The main repository is
at https://github.com/squirrel-prover/squirrel-prover, where the
examples of this repository have been verified to run for commit
`1ae7a84a36c199a107f4e66e97b180cf2d287656`.

With Squirrel installed, simply running `make` will verify all the proofs. All
proofs terminate in a few second, except for the `billing.sp`
verification, which takes roughly 3 minutes on a common laptop.
