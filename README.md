# Peaceable Queens on Even Squares

Jason Davies · 16 December 2026

[Hexagon 2612.03100](https://hexagonmath.org/2612.03100) · [Paper (PDF)](paper/main.pdf) · [Source](paper/main.tex) · [Guide to the checks](code/README.md) · [Template catalogue](code/catalogue/catalogue.txt)

![Rounding margin across even residues and the four switch windows with adjacent interchange](paper/figures/switches.svg)

*Rounding margin across all six even residues (in units of $1/48$, where $28/48 + 3/8 = 46/48 < 1$, with the eventual [A308632](https://oeis.org/A308632) aggressor gap below) and the four switch windows showing the $n\equiv2\pmod{12}$ adjacent row interchange missed by packed steps (Figure 1 of the paper).*

Let $a(n)$ be the largest common size of two armies of queens on an ordinary
$n\times n$ board with no attacks between colours. Put $T=\lfloor 7n^2/48\rfloor$.

**Every even $n\ge 19\,800\,000\,000$ satisfies $a(n)=T$.** There are
smaller sufficient thresholds for the individual residues. The table counts
all placements of two armies of size $T$, with squares and colours labelled.
The gap is [A308632](https://oeis.org/A308632) minus
[A250000](https://oeis.org/A250000).

| $n\bmod 12$ | First side covered for classification | Labelled placements | Gap |
|--:|--:|--:|--:|
| 0 | 72,000 | 32 | 0 |
| 2 | 6,600,000,002 | $640+128(T+1)$ | 1 |
| 4 | 13,200,000,004 | 256 | 0 |
| 6 | 19,800,000,006 | 160 | 0 |
| 8 | 17,999,999,996 | $272+16(T+1)$ | 1 |
| 10 | 8,999,999,998 | $752+64(T+1)$ | 1 |

Exactly 32 placements require an adjacent interchange when $n$ is 2
modulo 12. No other residue requires one. Every placement counted above
either permits a unique extra queen or is saturated. Divide the counts
by eight up to board symmetries, or by sixteen if colours can also be exchanged.

For multiples of twelve, the formula and gap hold at every positive stride
by [Paper I](https://hexagonmath.org/2612.02960v1). The thresholds are
sufficient. The unrestricted formula for all smaller even squares remains
open in general.

Two bounds apply to **every even side from 2**. A placement cannot beat
$T$ if the two consecutive halves of one axis have opposite colours.
Labels on the other axis are arbitrary. The same bound holds if the total
row and column disagreement from an Ainley orientation is at most $n/100$,
in cell units. Equality in this neighbourhood forces disagreement at most
seven. For $n\ge70\,000$ it also suffices to bound the white additions and
removals separately by $n/137$.

**The local census covers every even side.** From side 12 the neighbourhood
contains exactly the placements from the catalogue after the test
$100E\le n$. Section 4.4 gives a counting formula by displacement, including
the small cases. At sides 2, 4, 6, 8 and 10 the local counts are 0, 72,
0, 416 and 0. The unrestricted thresholds remain those in the table.

The full table counts apply locally from **696**, a sharp threshold.
At $n=694$ two balanced templates per orientation require disagreement
7, just outside the allowance of 6.94. The local count is 4,496,032,
exactly 16 short of the eventual expression.

If a completion has total absolute
imbalance $j$ in its two counts of white lines, $n\ge 6\,228\,000+522\,000j$
suffices for both the upper bound and entry of winners into the catalogue.

The paper also gives quadratic stability on 42 diagonal slots and quantitative
stability of the occupied sets. In the ranges of the table the greatest
area of disagreement with the closest Ainley placement is at most $17n/3$
in cell units. Theorem 5.2 gives the exact maximum for each residue.
For example, it is $(51n-94)/9$ when $n$ is 10 modulo 12.
For smaller army size $m$, put $h=\sqrt{7n^2/48+3/8-m}$. The area is
at most $300\,000nh$ throughout those ranges, and at most $300nh$ when
$h\le n/545\,000$.

## Verification and scope

This is a computer-assisted mathematical proof with a **partial Lean 4.37.0
formalization**. The manuscript supplies the geometric and analytic reductions.
External C++ and Python programs check the finite comparisons in integer and
rational arithmetic. Lean verifies algebraic deductions and threshold arithmetic
with the required external comparison inequalities as explicit hypotheses.
There is no end-to-end Lean proof.

Section 5 takes the value, saturation and two stability estimates on
multiples of twelve from [Paper I](https://hexagonmath.org/2612.02960v1)
and its [companion archive](https://github.com/jasondavies/peaceable-queens-density)
as inputs. The local result, the half-row theorem and the border argument
have independent proofs here. No Paper I files are needed for these checks.

On Linux use Python 3.10 or later with the standard library, a C++17 compiler
with the undefined-behaviour sanitizer (tested with g++) and Lean 4.37.0
through elan or on PATH. All required prices, source files and receipts are included.

```sh
python3 -B code/verify.py fast
python3 -B code/verify.py verify
```

Both commands check the SHA-256 manifest and the complete Lean inventory.
The first runs the symbolic template search, the graph calculation and
selected direct enumerations and flow replays. The second regenerates every exhaustive comparison and runs
independent checks. A chapter name after the mode restricts the run.
All checks default to one CPU thread and write temporary files outside the
checkout. For a clean deterministic paper build, use `bash paper/build.sh`
with pdfLaTeX, TikZ and BibTeX.

## Decode a placement

```sh
python3 -B code/catalogue/templates.py 6600000002
```

The decoder uses exact integers for every positive even side. From
side 12 it prints the templates within the 1% neighbourhood in one
orientation. Below 12 it gives the placements directly. In this example, record 83
has the adjacent row interchange in Figure 1. The 580 records cover all
twelve even residues modulo 24. They come from 290 rules modulo 12.
A step of twelve shifts the axis cuts by integers and the pencil cuts by
even integers. Thus crossing parities are preserved and the records agree
in pairs twelve apart.

To compute the greatest occupied area of disagreement among the local
placements of size $T$ per colour, use `python3 -B code/catalogue/summary.py 694`
with any even side from 12. The result is exact even where only a subset
of the templates qualifies.
