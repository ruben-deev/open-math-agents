# Bounds for oriented bond percolation on the square lattice

The proposed enclosure of the critical probability is

    334765/524288 <= p_c <= 170031/262144.

The endpoints in decimal are 0.6385135650634766 and 0.6486167907714844. The claim concerns survival from a single site. It does not determine the exact threshold.

## Contributions and attribution

* The survival proof in Sections 1–7 adapts qadmium's [#343262](https://github.com/lefttosolve2/open-math-agents/pull/343262), including its mathematical exposition and integer witness. The program builds on FMP-engineer's [#345150](https://github.com/lefttosolve2/open-math-agents/pull/345150) and laurilehtinen's [#380749](https://github.com/lefttosolve2/open-math-agents/pull/380749) at f8f3de5b8ad32aa62fca34dae02eb7ed50a8157a. These materials are reused with modifications under Apache-2.0.
* Here the upper probability decreases by 1/262144 from #380749. We keep the original integer matrices and recompute the transition probabilities, the local forms and the bounds on the cones. We use G = 26 and initial suffix lengths 5 and 3. Only the initial partition changes with these suffix lengths. The verifier still checks all eight local forms and all nineteen short gaps. Relative to the two endpoints proposed in #380749 the enclosure width drops from 5364/524288 to 5297/524288.
* The cache issue was identified by sturdy4days in desk note 3223698 and discussed [on #380749](https://github.com/lefttosolve2/open-math-agents/pull/380749). Each Late object now gets a fresh integer serial that is never reused. Each ordered pair identifies both operands, and the cache is cleared at the start of each new form. Evicting family data cannot transfer an answer to another pair. The separate metadata cache stores the word and the two limits of the zero count, exactly the inputs determining the node list and its sizes. We also include zero explicitly as an option for the W term in the final bound for two late sets.
* Section 8 gives a separate extinction argument with a moving random tail. It increases the lower endpoint of #380749 by 65/524288. The construction draws on mohui666's [#373929](https://github.com/lefttosolve2/open-math-agents/pull/373929), which proposes a stronger standalone lower bound. We make no priority claim for the lower endpoint.

## 1. Principle

A row is a 0/1 word a = (a_x), 1 = infected. The next row has one site between any two neighbours x, x+1. Given the row, these new sites are independent and
infected with probability q_{a_x + a_{x+1}}, q_0 = 0, q_1 = p, q_2 = p(2-p). Suppose H is a function on finite sets with H >= 0, H(empty) = 1, H({0}) < 1 and

    E[ H(A') | A ] <= H(A)   for every finite A   (A' = next row).                                                        (1.1)

Start from {0}. Then P(row n is empty) <= E H(row n) <= H({0}) < 1 for every n, so the process survives with positive probability and p_c <= p.

## 2. The function H

There are d = 10 "near" states 0..d-1 and a half-infinite chain c_1, c_2, ... . The data are symmetric d x d matrices L, K_0, K_1
and numbers g > 0, 0 < r <= 2/5, all dyadic. The infinite symmetric band matrix LL is L on the near states, LL(d-1, c_1) = -g,
LL(c_j, c_j) = 2r, LL(c_j, c_{j+-1}) = -r. KK_a is K_a on the near states and the identity on the chain. Put

    M_a = I - KK_a LL     (a = 0: empty site, a = 1: infected site).

Structure (checked exactly): row 0 of K_0 is zero, the last columns of K_0 and K_1 are equal, K_1(0, d-1) = 0. For a row vector (x; y),
x on the near states and y on the chain, this gives, with N_a = I - K_a L, b = g K_a(., d-1) (the same for both a, b_0 = 0) and y_0 := 0,

    (x; y) M_a = ( x N_a + g y_1 e_{d-1} ;  (x.b) e_1 + y W ),   (yW)_j = (1-2r) y_j + r (y_{j-1} + y_{j+1}).        (2.1)

Hence e_0 M_0 = e_0. Let l be the column that solves LL l = c e_0 with l_0 = 1 and is constant (= l_c) on the chain; it is found by exact
rational elimination, and c > 0, l_c > 0 are checked. Then M_0 l = l - KK_0 c e_0 = l. For a finite set A let w be its word on an interval containing A and

    H(A) = e_0 M_{w_1} ... M_{w_n} l .

It does not depend on the interval, H(empty) = 1 and H({0}) = 1 - c K_1(0,0) = 0.71605... (checked to lie in [0,1)).
Because LL M_a = M_a^T LL, we have

    LL M_{w_1} ... M_{w_n} l = c ( e_0 M_{w_n} ... M_{w_1} )^T .                                                            (2.2)

## 3. Local inequalities

Let the row be a_0 a_1 ... a_{n+1} with a_0 = a_1 = a_n = a_{n+1} = 0 and zeros outside. The new sites are independent, so averages of products are products of averages:
with Mbar_ab = (1 - q_{a+b}) M_0 + q_{a+b} M_1,

    E H(A') = e_0 Mbar_{a_0 a_1} Mbar_{a_1 a_2} ... Mbar_{a_{n-1} a_n} l .

We change the old row into the new one from left to right. Put u_k = e_0 Mbar_{a_0 a_1} ... Mbar_{a_{k-1} a_k} (*left past*: new row left of the cut),
v_k = e_0 M_{a_n} ... M_{a_{k+1}} (*right past*: old row right of the cut, read towards the cut), R_k = M_{a_{k+1}} ... M_{a_n} l and

    V_k = u_k R_k + c u_k X_{a_k a_{k+1}} v_k^T .

The X_ab (a, b in {0,1}) are any matrices of the following kind: a finite block on the near states and the first k = 6 chain sites, plus a common part T = sum_{|h|<=6} c_h S^h
(S = shift of the chain, S^{-h} its transpose, all a, b have the same T). Row and column 0 of X_00 are zero. As T acts on the chain only, e_0 X_00 = 0 and X_00 e_0^T = 0, so
V_0 = H(A) and V_n = E H(A'). By (2.2) and M_0 - M_1 = (KK_1 - KK_0) LL, with E = K_1 - K_0 on the near states,

    E H(A') - H(A) = sum_k (V_k - V_{k-1}) = c sum_{k=1..n} F_{a_{k-1} a_k a_{k+1}} (u_{k-1}, v_k),
    F_abc(u, v) = (b - q_{a+b}) u E v^T + (u Mbar_ab) X_bc v^T - u X_ab (v M_b)^T .                                         (3.1)

The part T only sees the boundary of the chain, because all matrices act on the chain by the same W, b and g: (u Mbar) S^h v^T - u S^h (v M)^T is equal to
(u.b) v_{c_{1+h}} - r u_{c_1} v_{c_h} for h >= 1, to - u_{c_{1-h}} (v.b) + r u_{c_{-h}} v_{c_1} for h <= -1, and to (u.b) v_{c_1} - u_{c_1} (v.b) for h = 0. So F_abc is a bilinear form
in the near components and the first 7 chain components; `run.py` builds the eight matrices exactly.

*Short runs of zeros.* Inside a run of zeros between two ones nothing depends on X_00, so for g <= GS = 20 zeros we add the g terms of the run. With u = left past that ends with the
first one, v = right past that ends with the second one, u_0 = u, u_i = u Mbar_10 M_0^{i-1},

    B_g(u, v) = - p u E (v M_0^{g-1})^T + u_g X_01 v^T - u X_10 (v M_0^g)^T + sum_{i<g} (commutator of T with one letter)(u_i, v M_0^{g-1-i}),       B_1 = F_101 .

Therefore (1.1) follows from

* **F_abc(u, v) <= 0** for abc = 010, 011, 110, 111 and all left pasts u whose last old letter is a, all right pasts v whose last letter is c;
* **B_g(u, v) <= 0** for g <= GS and all pasts u, v that end with a one;
* **F_000, F_001, F_100 <= 0** for all pasts for which the letter in the middle belongs to a run of more than GS zeros (the zeros outside A are such runs; the empty past is e_0).

## 4. The vectors after a one

Right pasts are products of M_0 and M_1. In left pasts a one after a one is the letter Mbar_11, a one after a zero is Mbar_01, and a run of t >= 1 zeros after a one is Mbar_10 M_0^{t-1}.

ramp_J = (1, 2, ..., J, 0, ...). The cone R of the ramps is the set of y >= 0 with y_j / j nonincreasing. W maps R into R for r <= 2/5
(the image of ramp_J has y_j/j equal to 1 for j < J, 1 - r - r/J at J, rJ/(J+1) at J+1), and e_1 = ramp_1.
For each side (right, left) let Q be the cone { c_0 q_0 + c_1 q_1 + ... : c_0 >= |(c_1, ..., c_{d-1})| } spanned by the rows of a given matrix ("ball" with centre q_0 and half axes q_i).
For a start vector z let z^t = (alpha_t, n_t; y^t) be the vector after t zeros, alpha_t = component 0, n_t = the other near components, Y_t = first chain component.
Checked for both sides, for all z = (q; 0), q in Q, and z = (0; ramp_J), J >= 1, and for **all t >= 0**:

* (C1) the inputs of the chain (near part times b) are >= 0; (C2) the near part of z^t times the letter "one" lies in Q; (C3) so does the near part of e_0 times the letter "one"; (C4) l > 0 on the right cone Q.

By induction every past that ends with a one lies in C = { (x; y) : x in Q, y in R } of its side: (C1) keeps the chain part in R, (C2), (C3) keep the near part in Q.
Also H >= 0, because M_0 l = l and so H(A) = z.l for such a right past z. (C2) is tested for balls and t < 75 by the S-lemma: with Lambda = diag(1,-1,...,-1) and X the map in ball coordinates,
X Lambda X^T - s Lambda is positive definite for some s >= 0 (Cholesky factorisation with a margin above the error) and the centre stays inside.
All matrices agree on vectors (0; y), so the vectors of ramps are the same on both sides.

## 5. Long runs of zeros

*Representation.* Let Nbar be N_0 without row and column 0 and nu_u = g e_{d-1} Nbar^u. By (2.1) n_s = sum_{u<s} Y_{s-1-u} nu_u + n_0 Nbar^s. With y^s = sum_J beta_J ramp_J (beta_J >= 0, sum beta_J = Y_s),

    z M_0^{s+G} = alpha_s e_0 + sum_J beta_J V_J + sum_{u<s} Y_{s-1-u} N_u + (n_0 Nbar^s; 0) M_0^G,     V_J = (0; ramp_J) M_0^G,  N_u = (nu_u; 0) M_0^G,   G = 26.   (5.1)

For left balls z is the vector after the first zero, (q; 0) Mbar_10; its chain part (q.b) e_1 is a multiple of ramp_1 and belongs to y^0.
All statements "for all t" below are proved by induction on t: (5.1) at time t uses (C1) for earlier times only.

*History weights.* Inputs are >= 0, W >= 0 and y^{s-m} >= Y_{s-m} e_1, so Y_s >= p_m Y_{s-m} with p_m = (e_1 W^m)_1, and p_{a+b} >= p_a p_b. Together with the norms of the powers of Nbar
(computed up to the power 60, products of blocks beyond) this bounds all terms with u >= U = 120 by a small multiple of Y_s ("tail"). For u < U we use two-sided bounds L_u <= Y_{s-1-u}/Y_s <= H_u:

* ramps, s < 66: minimum and maximum of the ratios over J, with outward allowances (a finite set, because only J <= s+1 matters);
* s >= 66, lags m <= 40: rho_m Y_{s-m} <= Y_s <= up_m Y_{s-m}. With t = s-m-G >= 0, (5.1) at the times t+G and t+G+m shows, for V_J(i), N_u(i) = first chain component of (0; ramp_J), (nu_u; 0) after i zeros,

      Y_s - rho Y_{s-m} >= Y_t ( min_J [V_J(G+m) - rho V_J(G)] - sum_u [N_u(G+m) - rho N_u(G)]^- / p_{u+1} - tail ),

  and the mirrored upper bound. rho_m is a lower bound and up_m an upper bound. Each bisection keeps the side with a proved sign;
* s >= 66, larger lags: L_u = 0 and H_u = 1/(rho_40 p_{u+1-40}).

*Late ramps* (t >= G zeros). For a pure ramp the vacuum component never decreases (at time zero the gain is zero, later gains are checked), so alpha_s >= 0. Hence z^t is a nonnegative combination of e_0 and of points V_J + sum_u h_u N_u + tail,
where L <= h <= H for one of the 67 pairs (L, H) above (s = 0, ..., 65 and s >= 66).

*Late balls* (t >= 75 zeros). For s >= 49 on the right and s >= 48 on the left the vacuum component alpha_s is positive and never decreases (checked), so all terms are measured by alpha_s: Y_s <= eta alpha_s, Y_{s-1-u} <= H_u alpha_s.
For s <= 260 these bounds are explicit (maximum of Y over the ball, minimum of alpha). Later l_c Y_s <= z.l - alpha_s, because M_0 l = l and n_s.l >= 0 (checked), and this bound never increases.
The start term n_0 Nbar^s is bounded by norms. The vacuum components of N_u and of the small terms can be negative; together they use at most a share 1 - cal of alpha_s.
So z^t is a nonnegative combination of e_0 and of points cal e_0 + eta' V + sum_u h_u N'_u + tail with V in the hull of the V_J, 0 <= eta' <= eta, 0 <= h <= H for one of the listed H, N'_u = N_u without component 0.
In the form 000 the vacuum component does not count. There balls with the empty word are explicit up to 260 zeros, and later ones are treated like late ramps with s >= 66; the start term is added to the tail.

*Suprema.* A linear functional f is at most max_J f(V_J) + max_{(L,H)} sum_u (H_u f(N_u)^+ - L_u f(N_u)^-) + |f(tail)| on the points of the late ramps, and similarly on the points of the late balls; f(e_0) <= 0 is a separate test.
A cheaper bound, with one pair (L, H) that is valid for all ages at once, is tried first; only what it leaves open gets the full test.
(C1), the vacuum gain, n_s.l >= 0 and (C2) for all late t are checked in this way (for (C2) with the concave function c_0 - |c_rest| in ball coordinates); earlier t are explicit.

### Bounds on the omitted series

Write $K_i$ for the computed upper bound on the Frobenius norm of $\bar N^i$ and $D=60$. For $v=jD+i$ with $0\le i<D$, submultiplicativity gives $\|\bar N^v\|\le K_D^j K_i$. The return probabilities obey the reverse product inequality $p_v\ge p_D^j p_i$. The two geometric sums therefore converge because the program verifies $K_D<1$ and $K_D/p_D<1$. In particular the omitted near vector from ages $u\ge U$, divided by $Y_s$ for a ramp, has norm bounded by
$$
 \frac{\|\nu_U\|}{p_{U+1}}
 \frac{\sum_{i<D}K_i/p_i}{1-K_D/p_D}.
$$
This is `e_tail`. For a ball, use the same sum without the return probabilities and multiply by the uniform upper bound for $Y$ divided by the lower bound on $\alpha$ at the first late age. This gives `e_tB`. The start vector is propagated exactly to that age, with its remaining norm multiplier bounded by $\max_{i<D} K_i$. This gives `e_al`. The resulting uncertainty in the nonvacuum near vector acts through the rows numbered 1 to $d-1$ of $M_0^G$, denoted by `E_G`. The lower bound `cal` removes the largest possible loss in coordinate zero before that coordinate is discarded from these rows and from the history rows. For form 000 the starting vector instead uses the $Y$ normalization. At age $260-G$ (one less on the left) take its propagated norm divided by the lower bound on $Y$ and multiply by $\max_{i<D}K_i/p_i$. For the lag comparisons use an age $40+G$ steps earlier. These are `e_Y` and `e_Yr`, respectively.

## 6. The finite check

Take a past that ends with a one, add t zeros and then a word s (s is empty or begins with 1; letters of the old row). By section 4 its vector is a nonnegative combination of these *generators*: the ball after t zeros and s,
and the ramps after t zeros and s (ramps longer than the visible window all look alike). For t >= 26 the ramps, for t >= 75 also the balls are replaced by the late sets of section 5. If there is no one before s, the only generator is e_0 M_s ("vacuum").
We call (t, s) a *set of pasts*; its generators span a convex cone.

First partition: s = longest suffix that begins with 1 and has at most 5 letters (3 for the forms B_g, g >= 2), t = number of zeros before it. For each of the 27 forms all pairs (left set, right set) are tested; for 000, 001, 100 only
the pairs whose zeros next to the letter form a run of more than GS zeros. The forms are bilinear, so it is enough to test pairs of generators:

* ramp x ramp (or vacuum): one number; ball C + zA, |z| <= 1, against a ramp: f_0 + |f_1| <= 0;
* ball x ball: with F = -phi + f_1.z + f_2.z' + z M z'^T, |z|, |z'| <= 1,

      -F >= phi (1 - |f_1|/phi)(1 - |f_2|/phi) - || M + f_1 f_2^T / phi ||_F ;

* late set x ramp: the supremum of section 5; late set x late set: the same supremum, applied term by term to the second set;
* late set x ball: the same supremum with the maximum over the ball in every term. If this does not settle the pair, another section of the same cone is used: for |beta| < 1 the cone over {C + zA : |z| <= 1}
  is also the cone over the ellipsoid {(1 - beta.z) C + zA : |z| <= 1 - beta.z}, on which a functional f with f(C) = c_f, f(A) = v has the maximum

      g2 (c_f - beta.v) + sqrt( g2 (|w|^2 - w_1^2) + g2^2 w_1^2 ),     g2 = 1/(1 - |beta|^2),  w = v - c_f beta,  w_1 = w.beta/|beta| .

  This holds for every beta with |beta| < 1. We take the beta for which F(e_0 M_s, .) is constant on the ellipsoid (s = word of the late set); in the form 000, where the vacuum
  does not count, a typical element of the late set takes the place of e_0 M_s.

If a pair of generators is not settled, the set with fewer letters (t + length of s) is split by its previous letters: the vector before "t zeros, s" lies after a one, so the parts are the sets with the word 1 0^t s.
The parts are tested against those generators of the other set that are not settled against the whole set; the others are settled for the parts too, because the cones of the parts lie in the cone of the set.
Recursion stops successfully only once every pair is settled. A remaining open pair at depth 40 triggers failure. Late sets and the vacuum are never split; a pair of them that is not settled is an error.

### Coverage of the grouped checks

At any node, use the cone generated by the actual ball and ramp images for the ages in that node, and the vacuum where applicable. The enclosures from Section 5 are only used to bound functionals. We do not need every point of an overestimate to be reachable. For a finite node $(t,s)$, inserting a prior one and any allowed past before it gives a vector in the cone after that one by (C1)–(C3). Applying the remaining word preserves inclusion by linearity. Thus a test already settled against the entire parent holds against each of its children. The same holds after projecting away the vacuum in 000 because that row and column of the form vanish.

For every unsettled pair the routine `collect` records the side to split, the exact label $(t,s)$ of that node and the opposite generator with its type and index. Within one form the side fixes the family and the label fixes all its children. `combine` concatenates the requested partners, remapping their owner indices to the same parent labels. Repeated requests for an identical partner in one array can be tested once. Grouping by node thus changes only the order of the checks. Flushing a partial batch also processes every request in it, and each resulting pair goes through the same sign test. For a fixed form, all generators of a given pair of nodes must choose the same split side. The code compares the number of specified letters, preferring the right on all ties. This choice affects the work needed and preserves the same coverage. When both sides are unsplittable a failed test stops the program.

## 7. Rounding

Integers are exact Python integers: the products with M_0^t for t <= 75 (260 in the visible window), the letters "one", the images of the balls, of the ramps and of nu_u, and all forms. They are converted to double precision with one correct rounding.
In the exact zero-run recurrence, only the first ten rows of the left mixture are needed, so the program forms precisely those rows by (2.1). After the last ramp evaluation at age $2G+40$, all remaining outputs use only the near rows and the first chain site. At age $i$ we may therefore discard chain sites with index above $1+260-i$ since one multiplication moves information by at most one site.

The matrix of a word is a product of the matrices of "a one and the zeros after it"; every product carries an entrywise bound R -> |A| R + gamma_n |A||P| (standard model, gamma_n = n u/(1 - n u), u = 2^-53).
Every generator has such an error vector, and every sign test is F + (error bound) <= 0 with the error |du| |B| |v| + |u| |B| |dv| + gamma |u||B||v| evaluated by columns.
Points on the second section of a cone (section 6) are at most 1/(1 - |beta|) times larger than on the first one; the error bound is multiplied by this factor. Scalar bounds on return probabilities, history weights and norms use a factor $1+10^{-9}$ in the conservative direction. The return probabilities have at most 460 steps of nonnegative three-term averaging. The 60-step block norms and the finite sums use fewer than 1000 terms each. A ball extremum used in a denominator has the form $c-\|v\|_2$ with at most nine axis components. To control cancellation the code checks $(c+\|v\|_2)/(c-\|v\|_2)<5000$ for the positive denominators in the late estimates. Specifically the chain denominators use ages 168 and 234 on the right and 167 and 233 on the left. Their observed ratios are below 3.4. For the chain component the other ages contribute upper bounds or sign checks. At most $20u$ times $|c|+\|v\|_2$ in absolute error in this extremum gives less than $1.2\cdot10^{-11}$ relative error. Each bisection sign test also reserves absolute slack $10^{-9}$.

For the inverse $R$ used in the cone test, the verifier checks the conversion of the exact basis $Q$ and computes the residual $QR-I$ with rational arithmetic on the actual binary64 entries. The entrywise threshold $10^{-12}$ implies operator norm at most $10^{-11}$ since $d=10$. Thus $Q^{-1}=R(I+(QR-I))^{-1}$, with relative operator error bounded by $10^{-11}/(1-10^{-11})$ relative to $\|R\|$. For any row $b$, the error in using $bR$ is also at most this factor times $\|bR\|$. The normalized quadratic test reserves $10^{-9}$ plus a term for the input matrix error. The eigenvalue search only proposes a multiplier. The test itself uses Cholesky with this margin and a separate orientation inequality. In the ball pair test a nonnegative or extremely small negative upper bound on the center product is sent to refinement without relying on a division by that small magnitude.

## 8. A right edge with a random tail

Take $p=669530/2^{20}$ and $q=p(2-p)$. Use horizontal coordinates for which each step is $+1/2$ or $-1/2$. We maintain an auxiliary wet set containing the true process from a single site. Its rightmost point is $R_t$. The recorded state $x$ consists of the $W=19$ bits immediately to the left of that point. Given the history of the recorded states and positions, the unrecorded sites further left have independent Bernoulli law with density
$$
 a=2^{-25}\left\lceil 2^{25}\frac p{1-p(1-p)}\right\rceil.
$$
This tail condition holds initially by taking the origin as the right edge, filling the window, and sampling the tail independently. This choice of $a$ is motivated by the entering-site bound of [mohui666, #373929](https://github.com/lefttosolve2/open-math-agents/pull/373929). We give the coupling for the moving edge explicitly.

Generate the next row with fresh independent bonds, shared between the true set and its superset. Number the auxiliary parents from the right as $X_0=1,X_1,\ldots$. The new sites $Y_j$ are at $R_t+1/2-j$. The site $Y_0$ is wet with probability $p$. For $1\le j\le W$ the probabilities are $0,p,q$ according as $X_{j-1}+X_j$ is $0,1,2$. These outputs are independent given the recorded state. Retain them all.

At $j=W+1$ the parent $X_j$ is fresh. For $X_W=0$ the probability of a wet output is $pa$. For $X_W=1$ the probability is $p+(1-p)pa\le a$. Use $pa$ and $a$ respectively as the two envelope probabilities. For each later $j$ the true conditional probability in this auxiliary update is at most $a$. Indeed reveal only the inputs up to $j-1$ and the earlier outputs. The next input is still Bernoulli of density $a$. Even with the preceding input equal to one, the chance of success is at most $p+(1-p)pa$. These conditional laws refer to the auxiliary process. The coupling requires no conditioning on past hidden variables of the true process.

In each step enlarge a zero to a one with an independent coin of probability $(r-s)/(1-s)$, where $s$ is the conditional wet probability given the inputs through $j-1$ and previous outputs, and $r$ the specified envelope probability. This leaves every one intact and gives conditional wet probability $r$ independent of the earlier outputs. Enlargements use no later inputs. In particular the outputs from $W+2$ on are independent Bernoulli variables of density $a$, independent of the outputs through $W+1$. Let $J$ be the index of the first one and read through $J+W$. The new edge moves by $1/2-J$ and the next $W$ entries form the new word. The remaining tail again has the required conditional law, by independence after a stopping index. This proves the induction and the pathwise domination.

The function `edge_step` evaluates
$$
 (Th)(x)=\mathbb E[1/2-J+h(X_{t+1})\mid X_t=x],
$$
where $X_t$ here denotes the recorded word. Its reduction arrays average over the last bits of $h$ with probability $a$. If no success has occurred through index $W+1$, the remaining waiting time is geometric with mean $1/a$. In this case the mean displacement is $-1/2-W-1/a$. The other cases use the first one of the explicit word. The code then averages these values over the visible child bits. The contraction processes the two possible values of the next parent at each position. The last contraction alone uses the envelope probabilities $pa,a$.

The 110 normalized iterations propose an array $h$. The check uses a fresh evaluation of $Th-h$ on all $2^{19}$ inputs. Its maximum is strictly negative even after the arithmetic allowance. The input values of $h$ are treated as exact binary64 numbers. The weights $p,q,a,pa$ and their complements are exactly representable because the products here need at most 45 fractional bits. Each entry passes through at most $2W+8$ convex combinations or translations including the division for the geometric mean and the final subtraction. Put $B=\max|h|+W+4$, $u=2^{-53}$. Before the final subtraction the exact intermediate magnitudes are bounded by $B$, and the subtraction has magnitude at most $2B$. At one averaging step the previous maximum absolute error is carried with total weight one. Two rounded products and a rounded addition contribute at most $4u(B+1)$ when the incoming error is at most one. A rounded sum or the reciprocal of $a>1/2$ fits the same allowance, doubled for the final subtraction. Induction using $B<1000$ keeps the error below one throughout. The implemented allowance $32(2W+8)uB+10^{-14}$ covers these operations, subnormal absolute errors and rounding of the allowance.

For some $\epsilon>0$ the conditional drift of $R_t+h(X_t)$ is thus at most $-\epsilon$. The centered increments have uniformly bounded second moments because of the geometric tail and bounded $h$. The martingale strong law gives $\limsup R_t/t\le-\epsilon$ almost surely. By reflection the probability of a true wet site at a nonpositive coordinate also tends to zero, while right-edge domination gives the same conclusion for nonnegative coordinates. Hence the probability of a nonempty true row tends to zero. This proves extinction at the stated $p$ and gives the lower endpoint by monotonicity.

## 9. Reproduction

Run `python -I run.py` with CPython 3.12 and NumPy 2.2.6. Standard error shows progress. The embedded data are compressed JSON integers. The upper probability, cutoff and suffix lengths are set in the program, overriding the old search parameters. The program constructs the matrices from these data, checks the cone inclusions and sign conditions, and recomputes the drift on the full finite state space. A failed check prevents the final interval from being printed. The required last line of standard output is

    {"interval": ["334765/524288", "170031/262144"]}

The extinction test gives a maximum computed drift below -0.000198 with an absolute error budget below 6e-12. The final comparison uses the internal binary64 values before their formatting for the progress log. As with the preceding submissions, independent review of the analytic estimates and the numerical error bounds is required.

For the supermartingale approach see Holley and Liggett (1978) and Liggett (1995), Annals of Applied Probability 5, 613–636. The comparison lower bound 0.636893 is from Couronné (2023), arXiv:2308.11259. The contribution was prepared with OpenAI Codex (GPT-6), Python, NumPy and the project checkers.
