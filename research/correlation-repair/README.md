# Exact Hamming repair of correlation matrices in a narrow positive interval

Research note for Left to Solve from Ruben Deev (@ruben-deev), prepared with OpenAI Codex. The application is motivated by [Martin Skilleter's MathOverflow question 468476](https://mathoverflow.net/questions/468476). Daniel Weber suggested Hamming distance in the comments there. The complexity theorem below is our derived formulation. The original post asks for references and a rigorous diagnostic. Priority of the interval reduction has not been established.

For a symmetric rational matrix $A$ with unit diagonal and off-diagonal entries in $[-1,1]$, let $D(A)$ denote the fewest unordered off-diagonal pairs that must be changed to obtain a real positive semidefinite matrix with unit diagonal. Edits count exact inequalities, with no tolerance.

**Theorem.** A polynomial-time mapping sends each such $A$ to a rational matrix $T$ of the same kind with every off-diagonal entry in $[0.49,0.51]$ and $D(T)=D(A)$. Consequently computing $D$ is NP-hard even on this interval. In those instances every principal submatrix of order at most 50 is positive definite.

### Construction

Write $n$ for the matrix order and $m=n(n-1)/2$. Use $n$ primary indices and $2m+1$ disjoint auxiliary sets called frames. Put $q=1/2$, $b=7/10$, $a=1/100$ and $d=1-q-b^2=1/100$. Choose orthonormal $g,e_1,\ldots,e_n$ and set $e_0=0$. Define $h_i=\sqrt q\,g+b e_i$ for each primary index and $c_j=\sqrt q\,g+a e_j$ for $0\le j\le n$.

In each frame, for each $j$ introduce 64 unit vectors $w_{jt}=c_j+z_{jt}$. The 64 offsets form a centered regular simplex of squared radius $1-\|c_j\|^2$. Each simplex occupies its own 63-dimensional space orthogonal to the others and to $g,e_1,\ldots,e_n$. For instance take the vectors obtained by subtracting the mean of the standard basis vectors in 64 dimensions and scaling them all to the stated radius. Their mean is zero, so their translated mean is $c_j$.

Give $T$ unit diagonal. Between auxiliary indices use their dot products. Between primary $i$ and auxiliary $w$ use $\langle h_i,w\rangle$. Between different primary indices use $q+d A_{ij}$.

The primary pairs are in the required interval. Mixed pairs take the values $q$ and $q+ab$. Auxiliary pairs in different simplices take the values $q$ and $q+a^2$. Within one simplex the value is $s-(1-s)/63$ where $s=\|c_j\|^2\in\{q,q+a^2\}$. All these numbers are rational and in the interval. These formulas compute all entries of the output directly in polynomial bit complexity. Its order is $n+64(n+1)(2m+1)$.

### Preservation of the optimum

Let unit vectors $u_i$ realize a repair of $A$ and place them in an orthogonal extra space. The new primary unit vectors $h_i+\sqrt d\,u_i$, together with the original auxiliary vectors, give a repair of $T$ changing exactly the originally edited primary pairs. Thus $D(T)\le D(A)\le m$.

Conversely, an optimal repair of $T$ changes at most $m$ pairs. At most $2m$ frames touch these edits, so a frame survives with every incident entry unchanged. The repaired unit Gram vectors for this frame have their original Gram matrix. The linear map identifying the two sets of frame vectors is a well-defined isometry between their spans, because the squared norm of every linear combination is determined by the Gram matrix. Use that identification and denote the frame span by $H$.

All $c_j$ are averages inside the frame, so $g=c_0/\sqrt q$ and $e_i=(c_i-c_0)/a$ belong to $H$. Thus $h_i\in H$. The repaired primary vector $v_i$ has the same dot products against the frame as $h_i$, hence $v_i-h_i$ is orthogonal to $H$. It has squared norm $d$. Setting $u_i=(v_i-h_i)/\sqrt d$ gives unit vectors with
$$\langle v_i,v_j\rangle=q+d\langle u_i,u_j\rangle\qquad(i\ne j).$$
Their Gram matrix repairs $A$ using exactly the edited primary pairs, proving $D(A)\le D(T)$.

### Complexity and local checks

For signed off-diagonal input $A_{ij}\in\{-1,1\}$, $D(A)$ equals the minimum number of disagreements in a signed complete graph partitioned into at most two classes. A sign vector $x$ realizes its agreements by $xx^\mathsf{T}$. Conversely, in any Gram repair, preserved edges have dot product $\pm1$, so their unit vectors are equal or opposite. Choosing one orientation per connected component gives signs preserving every such edge. The required NP-hardness is [Giotis and Guruswami, Theorem 2.1, Theory of Computing 2 (2006)](https://doi.org/10.4086/toc.2006.v002a013).

For a principal submatrix of order $r$, subtract $(I+\mathbf{1}\mathbf{1}^\mathsf{T})/2$. The symmetric error has zero diagonal and maximum absolute row sum at most $(r-1)/100$. Its spectral norm is bounded by the same number. Thus the original submatrix has least eigenvalue at least $1/2-(r-1)/100$, positive for $r\le50$.

### Lean verification status

[CorrelationRepair.lean](CorrelationRepair.lean) verifies the untouched-frame counting argument, propagation of equality to the anchor span, and both Gram encoding and decoding lemmas under their explicit geometric hypotheses. It compiled with Lean 4.33.1 and mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. The axiom audit reports only propext, Classical.choice and Quot.sound. The simplex realization, isometric identification of frames, edit-optimum bookkeeping, polynomial-time model, NP-hardness transfer and local spectral corollary are supplied in ordinary mathematics here. This is a research note for eligibility review, not a submission to the proof checker.
