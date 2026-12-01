# The twelve-point case of the powerset partition game

[中文证明](中文证明.md) · [English proof (PDF)](proof.pdf) · [LaTeX source](proof.tex) · [C++ verifier](verify.cpp) · [Certificate](certificate.txt)

## Problem Statement

Partition all nonempty subsets of a finite nonempty set into $m$ nonempty blocks. Choose the first point freely. A block is active if it has a member meeting the chosen set. A later move selects a point from a member of an active block that is disjoint from the chosen set. Wiesner asks whether some terminal play activates at least $\lceil m/2\rceil$ blocks. [MathOverflow 455120](https://mathoverflow.net/questions/455120)

## Main Result

The conjecture holds for every ground set of size at most twelve. The new certificate covers twelve points and 25 through 125 blocks. It checks all 347,276 profiles of minimum terminal covers allowed by the proof, with 18,434,339 profile and block-count pairs passing the initial checks. Earlier results cover the smaller ground sets and the other ranges of block counts. [Eleven-point certificate](https://github.com/Thaumy810975/powerset-partition-game-eleven) · [Few-block theorem](https://github.com/Thaumy810975/powerset-partition-terminal-covers) · [Density bound](https://github.com/Thaumy810975/powerset-partition-game-density)

## How to Verify

Run a C++20 compiler and compare the output with the certificate.

```sh
c++ -O3 -std=c++20 verify.cpp -o verify
./verify
./verify --direct
```

Both runs end with `PASS: all twelve-point cases with 25 through 125 blocks`. The second run independently enumerates the subsets and traces used in the single-block refinement. Both runs also compare the number of enumerated profiles with an orbit count from Burnside's lemma. Rebuild the English PDF with `tectonic proof.tex`.

## Proof Overview

A smallest cover by reachable terminal sets tags each point. All members of a block must have the same signature of tags. The absence of a long legal prefix limits the number of witnesses for moves by a shattering argument. For the largest possible shattered traces, the proof also tests whether the unchosen points can hold enough inactive blocks. In the opposite direction, each profile gives a lower bound on the witness count by charging integer prices to terminal-score constraints. Every admissible profile fails one of these bounds.

## AI Assistance Disclosure

Zhang Weizhi (Capital Medical University) directed the project. OpenAI Codex developed the proof, wrote and ran the checker, and drafted the materials. The code uses exact integers and can be run independently with a standard C++20 compiler. Independent human review has not been recorded.

The code is under the [MIT license](LICENSE). The text, PDF and certificate are under [CC BY 4.0](LICENSE-CC-BY-4.0.txt).
