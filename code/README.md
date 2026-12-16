# Verification and scope

This is a computer-assisted mathematical proof with a **partial Lean 4.37.0
formalization**. The manuscript supplies the geometry and analysis.
External C++ and Python programs check finite comparisons over the integers
and rationals. Lean verifies algebraic deductions and threshold arithmetic
under explicit hypotheses that include those comparison inequalities.
There is no end-to-end Lean proof.

Section 5 uses Theorem 1.1 and Propositions 4.1 and 5.2 of Paper I
as stated inputs. Its companion archive supplies the earlier verification.
Section 7 includes a fresh check of the contact bound and sign tests at
population six. All computations here run from this checkout alone.

## Reproduction

Run from the repository root. The default mode is `fast`.

```sh
python3 -B code/verify.py fast
python3 -B code/verify.py verify
python3 -B code/verify.py verify catalogue transport
python3 -B code/verify.py verify orientation --scalar
```

The last two examples select chapters. Any selection still checks the
manifest and the presence of all proof files. The script needs Python
3.10 or later without `-O`, a C++17 compiler (`CXX`, default `g++`) and
Lean 4.37.0. There is no package installation step. The C++ flags include
`-Wall -Wextra -Werror -pedantic -fsanitize=undefined -fno-sanitize-recover=all`.
Only the orientation code takes advantage of optional AVX-512 integer
instructions. Use `--scalar` to omit the machine-specific flags. Temporary
binaries, decompressed tables and generated projection records stay outside
the checkout. No solver or floating-point optimization is involved.

| Chapter | Paper | Both modes | Additional work in `verify` |
|---|---|---|---|
| `lean` | §§2–9 | Proofs, declaration inventory and axiom dependencies | Same |
| `catalogue` | §§2, 4–5 | Constructions, symbolic cases, exact occupied areas, table, decoder and selected direct counts | Direct enumeration on every even side from 12 through 742 |
| `half` | §6 | Balanced cuts, all unbalanced coefficients and six unbalanced panels replayed | Recompute all unbalanced cuts and extra conflict packings |
| `local` | §§3–4 | All interval and quadratic tests, all 1,064 required flow and cut pairs | Compare the prefix bound with unrestricted cuts on 12 more sides |
| `orientation` | §7 | Singletons, price samples, all projections and graphs from the recorded list | Exhaust the comparison domain, regenerate that list, extend the independent cut sample |
| `transport` | §§5, 8–9 | Section bounds, all listed and single-exception comparisons, samples of double exceptions and borders | Exhaust the double exceptions and enlarge the border samples |

The small `.log` files record expected outputs. The runner compares them
byte for byte. Counts of samples and tests of deliberately altered inputs
describe checks on the implementation. No inference to untested sizes is
made from samples. In particular, the border formulas for arbitrary sizes
follow from §§5 and 9 and the integer lemmas in `lean/Transport.lean`.

## Lean files

[proof_audit.py](../lean/proof_audit.py) reads each file with a single
namespace and a fixed declaration count, appends a `#print axioms` query
for every declaration, invokes Lean with warnings as errors and checks the
answers against `propext`, `Classical.choice` and `Quot.sound`. The files
have no imports. To see the exact hypotheses of a deduction, read the
corresponding theorem statement.

| File | Main deductions |
|---|---|
| [Local](../lean/Local.lean) | Restoration budgets, prefix bounds, local losses, rounding, progressions and the six placement counts |
| [Global](../lean/Global.lean) | Weighted cropping, entry and occupied-area estimates |
| [HalfRows](../lean/HalfRows.lean) | Sampling identities, polynomial comparisons and the prescribed price |
| [Orientation](../lean/Orientation.lean) | Block laws, the thirteen records, charges, cut and screening bounds, graph inequalities |
| [Transport](../lean/Transport.lean) | Triangle and residue arithmetic, moments, border counts and sufficient sizes |

## Catalogue

[progression.py](catalogue/progression.py) works with integer-valued
polynomials $a+bu+c\binom{u}{2}$ on all integers $u\ge0$. It checks
divisibility of the two nonconstant coefficients before division and
requires fixed order for every pair of endpoints compared. Even
consecutive distinct members of a sorted list must stay strictly
ordered. Equality of records means coefficient equality.
[attain.py](catalogue/attain.py) uses $k=3+u$ to check all three
constructions of §2 and counts the intervening small sizes directly.

The text file [catalogue.txt](catalogue/catalogue.txt) is a sorted list for
one orientation. Each row has 15 decimal integers. For each even `r` modulo
24 write `n = 24k + r`. Positions and bits start at zero.
The two blocks of 290 records agree except for the residue field. They
allow a direct comparison with both parities of the quotient by twelve.

| Fields, numbered from 1 | Interpretation |
|---|---|
| 1 | `r` |
| 2–5 | Twice the displacements from `n/2, n/4, n/2, 3n/4` in that order |
| 6–9 | At each displaced cut, 0 keeps the step. A 1 exchanges the two lines at offsets `(-1,0)`. At most one of these fields is nonzero |
| 10–11 | White and black excesses over `floor(7n²/48)` |
| 12–15 | Four bit masks for even sums, odd differences, odd sums, even differences |

Each toggle mask indexes the increasing list of free indices of that parity
in §4. The low bit is the first index. The method `Model.__init__` builds
these four lists from the strict windows around the displaced switches.
[templates.py](catalogue/templates.py) resolves the masks to physical
toggles on the long progression, then evaluates the endpoints and toggles
at the requested side. This order matters on the small boards where the
search windows overlap. It retains just the rules with `100E <= n`. The command

```sh
python3 -B code/catalogue/templates.py 6600000002
```

prints, for each template, a number followed by half-open white row and
column intervals, the inclusive sum cutoff and toggles, three difference
cutoffs and toggles, and the counts. With row `i` and column `j`, read
`s = i + j + 1` and `d = i - j`. For cutoffs `s0` and `(l,0,u)` the initial
white tests are `s <= s0` and `d < l or 0 <= d < u`. Complement a test on
each of its listed toggles. Fill all agreements and, when a colour has one
queen too many, delete any one of that colour. Apply reflections and
transposition to obtain the other seven orientations. Below side 12
the decoder prints the white and black coordinate lists directly. Its
self-test counts these placements across all eight orientations and
checks for duplicates.

* [guards.py](catalogue/guards.py) checks the finite constants behind the
  forced windows. [classify.py](catalogue/classify.py) tests 1,751 axis
  pairs across the six progressions modulo 12, with at most one interchange.
  The quadratic form is evaluated on doubled coordinates. The script
  computes affine counts in $k=57+u$ for $n=12k+r$, then separates the two
  parities of the crossings. For each it maximizes all three linear
  functionals of §4. The two extra maxima force the slope to vanish.
  The search branches even on ties and checks the sorted catalogue
  byte for byte. The cuts and toggles in every winning record are
  within four of the corresponding reference switches. The classifier
  checks every coefficient in the local counting polynomials of §4.4.
  The total axis disagreement is at most seven. Only two records per progression at
  side 10 modulo 12 attain seven, and both are balanced. These alone
  are outside the 1% neighbourhood at side 694.
* [summary.py](catalogue/summary.py) checks the residues, the gap, the
  example in Figure 1 and the exact worst area in Theorem 5.2. It
  subdivides one cell into 144 equal triangles and translates each test to
  the full lattice. With the same polynomial arithmetic it checks the
  vanishing quadratic term, value at index 57 and slope for every
  template, allowing the largest deletion
  cost on a surplus. Entry 83 is zero-based
  within each of the progressions 2 and 14 modulo 24. The classifier
  checks the four interchanges per progression. The decoder also checks
  the pairing by half turn and colour exchange at 36 test sizes, plus
  the loss of 16 labelled placements at side 694.
* [literal.cpp](catalogue/literal.cpp) independently searches from
  individual cells without reading the catalogue or the long-board
  windows. It starts with all eligible axes and both pencils free.
  Let `f = 4Q` for a candidate displacement and `w = 18 + (7n² mod 48)`.
  In units of $1/(2Z)$ the score difference `g` for a single bit may be
  used to force a choice when `840g > Z(35w - 12f - 720M)`. The propagation
  queue updates both forced and possible counts at crossings. Each of
  the two parity searches has at most nine free sums and 21 differences.
  Each normalized agreement set is checked pointwise and must have
  enough occupants to recover the template after any allowed deletion.
  On sides 12 through 692 there are 12,396 records. At 694 there are
  100. From 696 through 742 each of the 580 templates occurs twice.
  The full replay tests 23,675 candidate axis pairs. The short replay
  uses 13 sides, including 694 and 696.
* On each of these boards the same C++ program clips unit cells against
  the two white pentagons in coordinates scaled by six and takes the
  half turn for black. It checks for a wholly interior cell of any surplus
  colour and bounds the disagreement after deletion. The Python replay
  matches the normalized labels, the two counts and the filled disagreement
  in units of 1/144 for every record. It also checks the separation of
  distinct ideal orientations on 576 triangles and identifies the
  112 triangles vacant in all eight. To evaluate the exact
  maximum on a given even side from 12, run
  `python3 -B code/catalogue/summary.py 694` with the desired side.

## Local bound

Both modes run the complete local check. For `100 <= n < 512` even,
[clips.cpp](local/clips.cpp) maximizes the score with a bonus on each
white pencil bit. It tests the margins and recurses over exceptional
lines and residual imbalances as in §3. A feasible flow and attaining
cut certify each optimum. [checks.py](local/checks.py) covers all 206 sides.
There are 26 exceptional sides, 326 pinned optimizations and 1,064 flow
and cut pairs in total, with 22,039,000 cell edges. After the corner
payments each restoration gains strictly more than the rounding slack.
No cut table is needed.

For `n >= 400`, §3 proves the prefix bound on the pencil supports.
[coarse.py](local/coarse.py) rounds this bound outwards, intersects
the allowed intervals and checks every knot of the resulting axis gains.
There are 36,053 knots on the 1,444 sides from 512 through 3,398 and 23 in the
scale-independent test above. From 512 through 3,398 the doubled gain
per far line exceeds two. The bound for separate additions and removals
uses 547 knots. Here each line belongs to one of four fixed ranges. The
program averages the gain bounds for that range over 24 equal steps
of the restoration, using the right endpoint of each step. Only the average
must be negative.

For a separate test of the proof,
`verify` compares the bound with a minimum cut without the prescribed
white bits on 12 more sides from 512 to 3,400. The least maximizer with
those bits free lies below any upper clip with the same bonus, by
supermodularity.

[forms.py](local/forms.py) and [windows.py](local/windows.py) check the
polynomial identities, inverse form estimates, leading minors, rounding
losses and the filter in §4. All arithmetic is exact.

## Half rows

[bounds.py](half/bounds.py) handles balanced columns. [domains.py](half/domains.py)
constructs the unbalanced domains in §6. [compare.py](half/compare.py) and
[checks.py](half/checks.py) verify their coverage and the interpolated
comparisons. The common [flow.cpp](half/flow.cpp) checks the flow and the
cut and scores the physical bits.

After XZ decompression, `balanced.txt.xz` and `other.txt.xz` contain 31 and
124 panels. Each starts with `@` followed by its name. The balanced header
gives `d k deficit lo hi D`. The unbalanced header gives just `D`, with the
domain specified by the name. Each remaining line has a vertex index, one
of the price keys in §6, the indices of the test and its signed numerator
with denominator `D`. Missing entries are zero. The checkers validate signs,
support, drift cancellation and any fixed bits before forming the cuts.
The orientation endpoints `lo,hi` are in quarter units.

The 3,779,170 balanced cuts run in both modes. For unbalanced columns
[receipts.txt](half/receipts.txt) records maxima by panel and coefficient.
The short check substitutes these records outside six selected panels.
The full check regenerates them from 13,726,720 cuts and tests all 322
coefficient inequalities, including point domains. The extra matchings in
[challenge.py](half/challenge.py) and [checks.py](half/checks.py) give
independent small-board tests.


## Orientation

For two singletons [crosscheck.py](orientation/crosscheck.py) takes
all 111,628 unordered pairs of masks with six ones up to reversal.
A matching of opposite-colour cells on common diagonals gives an upper
bound by deleting at least one cell per edge. The checker verifies
each matched pair and disjointness. Six cases remain at 42. In these,
for each axis reversal and sum carry it fixes the bit or two votes
that would force a wrong sign and checks the bound 41 by a new
matching. There are 208 such checks. Transposition preserves all sum
tests, and the difference carry shifts every index by the same amount.

[check.cpp](orientation/check.cpp) implements three passes of the calculation
in §7. Here are details of the domains and of all the early exits. The
program first bounds the maximum score on every pair of blocks. Then it
finds all block pairs that can come within $1/160$ of the bound. Finally
it projects the qualifying cuts onto the bits used by the potentials.

### Prices

Write $L=490176000$. For a pencil word $T$ let $\sigma_i=2T_i-1$.
For either of the two default prices use the same vector at all three
tags, with $a=9$ or $10$.

$$
 Q_a(T)=\frac{aL}{80}\sum_{i=0}^{23} w_{\min(i,23-i)}\sigma_i,
 \qquad w=(0,0,0,0,0,4,5,6,8,9,10,12).
$$

The assignment depends just on the ordered pair of normalized masks.
There are $1586^2=2515396$ such pairs. Of these, 2,470,070 use $Q_9$,
35,222 use $Q_{10}$ and 10,104 use individual assignments.

* `pairs.txt` lists 328 replacements at populations 5 and 7, by low mask,
  high mask and one-based profile number. `profiles.txt` supplies the 38
  numbered profiles at scale $L/60$.
* `defaults.txt.xz` lists all other changes from $Q_9$ as low mask, high
  mask and either 10 for $Q_{10}$ or 0 for an individual assignment.
* `rows.txt.xz` contains the scale $L$, number of profiles and number of
  assignments, followed by 5,407 unnumbered profiles and 9,776 assignment
  triples with zero-based profile indices.

Each profile starts with six marks $m_0,m_1,m_2,n_0,n_1,n_2$, each $-1$
or an index in $[0,24)$. Read the 24-component vectors $q_0,\ldots,q_8$
in order, omitting $q_{3+j}$ if $m_j=-1$ and $q_{6+j}$ if $n_j=-1$.
At tag $j$ the price is

$$
 (q_{j+3b}+c q_{j+6})\cdot\sigma,\qquad
 b=T_{m_j},\quad c=\sigma_{n_j}.
$$

Set the corresponding multiplier to zero at an absent mark. The two
pencils have separate prices of this form. Their sum is multiplied by
six minus the member population in the block's own frame.

### Corner scores and cuts

The thirteen records in `cases` are compared with `Orientation.cases13`.
For each mixed row, the first two entries give its two phases. Then each
member has its sum tag and **two minus** its difference tag. For a mixed
opponent and a relative colour change $e$ use the column member
$j\mathbin{\mathrm{xor}}e$ at position $j$. Complement the mask if $e=1$.
Take the column price on the sum and the reversed difference, both
complemented if necessary. The weights at the two positions on an axis
with deviations $u,v$ are $v,u$ in its own frame. The column weights
must therefore be permuted too. Transposition exchanges the two pairs
of tags, toggles the lower phase bit, and sends $(i,j)$ to
$(j\mathbin{\mathrm{xor}}e,i\mathbin{\mathrm{xor}}e)$. It preserves the
weighted score and permutes the 592 rectangles, so it suffices to test
one order of the two blocks.

`Transport::maximum` uses one vertex per pencil bit and one link per
equal-colour candidate. A white candidate with pencil bits $s,d$ has
value

$$
 4Lsd=2L+2L(s-1/2)+2L(d-1/2)-2L|s-d|.
$$

Complement the bits for black. The constant after subtracting the
target is $L(4(6-I)(6-J)-24)$ with physical populations $I,J$.
At most eight physical marks must be fixed. Each branch adds a load
$1024L(2b-1)$ for each prescribed bit $b$ and subtracts $512L$ from
the constant, leaving that assignment's objective unchanged. With the
marks pinned the remaining charges are linear in the spins.

Replace $-2L|s-d|$ by $f(d-s)$ with $|f|\le2L$. The constant plus half
the sum of absolute loads is now an upper bound. Sending load along
links keeps such a bound valid. Transfers remain feasible across
branches as the links are unchanged. A branch can stop as soon as its
bound cannot improve the best attained value. The routine evaluates
the final maximum on the actual masks, pencil words and charges.
The cache key has two 12-bit masks, a two-bit phase, two 18-bit
profile and tag fields and a colour flag. A slot-independent linear
column profile makes the colour flag redundant at fixed physical
masks, since the signs of multiplier and spin cancel.

### Exhaustive comparisons

For screening, add $L/40$ per corner, equivalent to adding $1/160$
to the sample score. Discard only on a **strictly negative** upper
bound after shifting. Keep ties. For individual weights $v,u$ and
$h,g$ the shifted maximum of the weighted sum may not exceed
$(u+v)(g+h)L/40$. Use factor one for a singleton. This checks the
original bound as well as finding close comparisons.

1. **Two defaults.** `Baseline::make` tabulates the four phases for
   $(9,9),(10,9),(10,10)$. The default prices are invariant under bit
   reversal and odd under complementation. Reversing an axis interchanges
   the pencil words, reversing both words as well for row reversal.
   The permutations of phases 0 through 3 are $(0,2,1,3)$ for rows
   and $(3,1,2,0)$ for columns. Simultaneous colour exchange leaves the
   result unchanged. Thus 804 low representatives against 2,080 general
   representatives suffice for 20,067,840 maximum evaluations.
   The compressed unit is $(L/60)/160$ and the shift is four such units.
2. **First elimination.** Up to independent reversals of either member
   and simultaneous complementation with member swap, there are
   $804\cdot805/2=323610$ default row tests. Against $Q_9$ allow the
   two phases independently and maximize the weighted row score at
   each opposite population $i$, giving $q_i$. To remove a $Q_9$ class
   require $q_6<0$ and $h q_{6-g}+g q_{6+h}<0$ for all $1\le g,h\le6$.
   This relaxed test ignores orientation only because all phases are
   free. Expand all directions when assigning a price.
3. **One default opponent.** For a directed row pair let $A(y)$ bound
   its weighted sum against one opposite word $y$. Use the thirteen
   records, reducing to the six phase pairs when both profiles are
   defaults. Check singletons directly. For all other words use
   $B(y)=60A(y)/|6-I_y|$. On opposite deviations $g,h$ the sum of the
   two $B$ values is $60/(gh)$ times the required weighted upper bound.
   Sort and retain pairs of nonnegative sum. Expand every realization
   with the required price including reversal and relative colour.
   Refining upper bounds during the scan can only shorten the retained
   list. `Extended::defaults` applies the same test to each custom row
   against both default prices. The table of possible opponents includes
   a pair whenever any allowed realization uses the given price.
4. **Transfer reuse.** For an unmarked custom row, `get0` solves the
   problem at tag one on both pencils with $Q_{10}$ on the column.
   To change prices keep those same feasible transfers and add the
   exact change to the linear loads. Use the absolute load bound, taking
   the signed load at a marked column bit for each consistent choice
   of marks. `proposal` supplies such an upper bound for one word and
   `trial` uses exact maxima. The table of initial transfers for the
   reversed column follows by interchanging the two pencils. Rows with
   the same profile can reuse a guide for the same endpoint mask.
5. **Two custom assignments.** There are $10104\cdot10105/2=51050460$
   unordered comparisons with repetition. For an unmarked opponent let
   $\Delta_a$ be its largest vector distance in the 1-norm from $Q_a$
   over the three tags. Substitution increases a corner bound by at most
   $2|6-I_y|\Delta_a$. Hence it suffices that the larger sum of the
   two $B$ values over relative colours, plus $240(u+v)\Delta_a$, be
   strictly negative for either default. The reference values include
   words which never use this default. Otherwise `easy` tries the reused
   transfers on the 144 corner types. On an unmarked opponent, for
   corners of surviving rectangles, `reroute` sends additional load down
   single arcs with at least $L$ of residual capacity. In the half-load
   units of `get0`, send at most $L/2$ and at most the magnitudes of the two
   opposite loads. Each arc is used at most once, and no sign reverses,
   so this reduces the upper bound by twice the amount sent in these
   units. Remaining rectangles are tightened by exact corner maxima. Marked rows go directly to exact optimization.
   All possible survivors are rechecked by `rect`.

The default corner integers are bounded in magnitude by
$640\cdot102+2\cdot6\cdot2\cdot108\cdot20+4=117124$, using
$0\le K\le144$ and the sum 108 of the reflected vector. Their products
and sums, including the ratio filter, fit in signed 32 bits. The general
calculation uses signed 64 bits. Each vector entry is at most $4L$ in
magnitude before combining marks. A vertex has at most $24L$ of cell
loads, $24L$ of net incident transfers, $1024L$ of pin and $96L$ of price
load per axis. These bounds also cover the sums of 24 absolute values in
the optional vectorized code. The products with member weights, the
factor 60 in the filter and the sentinel $10^6 L$ fit in 64 bits.

### Joint edges

The first two passes produce `S` records for singleton opponents and
`E` records with template masks in both directions for mixed ones.
`verify` requires their concatenation to match decompressed `active.txt.xz`.
[paths.py](orientation/paths.py) deduplicates records and requests all
19,772 ordered projections.

For each qualifying rectangle `probe` divides the full shifted surplus by
each corner's positive integer weight, rounding down. It may take the
largest allowance over rectangles sharing those corners. If the corner
maximum is $m$ and the allowance is $d$, the optimization is repeated
at a fixed threshold $m-d$. The extra unit in `send` is essential here
because equality qualifies. Within each surviving marked branch, let
$z$ be its upper bound less this threshold. A load of magnitude greater
than $z$ forces its sign. A directed residual capacity greater than $z$
forces the implication from the tail to the head, since violating it
would cost more than $z$. Take transitive closure and enumerate all
compatible projections on bits 5–18 of both pencils together. Keeping
the branches separate retains the joint restrictions at tied optima.

The projected record stream is checked by SHA-256. The graph pass
checks coverage of every template bit, takes Cartesian products of the
two corners (161,480 products), adds reflected edges and verifies the
penalty inequalities at all 193,403 edges. [crosscheck.py](orientation/crosscheck.py)
uses [prices.py](orientation/prices.py) and literal score differences
on a separate sample of up to ten comparisons. It includes single-bit
rewards to test projections of positive loss.

## Twelve triangles and borders

[fields.txt](transport/fields.txt) has common denominator 4096. The first
four blocks `p c br bc` are the signed prices and the two nonnegative
vectors of §8. The blocks `g u v` each have twelve rows, in the triangle
order of [project.py](transport/project.py). They are indexed respectively
by the 48 pencil positions and the two lists of masks in §7. Inactive
positions have zero coefficients.

`project.py` checks the triangle projections, both limits of every sixth,
all 5,184 seeds per coordinate at step 72, and the global rounding costs.
It passes the axis section weights and 324 seeds per axis at step 18 to
[stars.cpp](transport/stars.cpp). That code checks 540 ordinary comparisons,
generates and verifies the single-exception prices, then handles all
$4081\cdot4093\cdot6=100221198$ double-exception cases in full mode.
For links of spin variables $s,d$ the transfer bound is $sd\le1+f(d-s)$
with $|f|\le1$. For every case using transfers the code also scores a
maximizing cut by direct substitution.

[border.py](transport/border.py) checks the signed endpoint square sums
against the same table. It also counts the two strips per axis and the
corners on selected boards, separates the two colours and checks which
bands can reach each strip. It tests the inequalities on perturbed
assignments. In the full run there are 750 strip tests and
12,000 such assignments. Sections 5 and 9 and the Lean interval lemmas handle
the unbounded range of sides.
