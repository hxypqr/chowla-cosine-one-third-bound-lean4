# The two heat times

This note derives the coefficients in the formal proof of the diagonal
estimate. All circle averages use $dx/(2\pi)$ on $[0,2\pi]$.

For a finite set $A$ of positive integers and arbitrary real coefficients
$d_a$, set

$$
U(t,x)=K+2\sum_{a\in A} d_a e^{-a^2 t}\cos(ax),\qquad W(t,x)=U(2t,x).
$$

If $U(0,\cdot)\ge 0$, the theorem `Chowla.Weighted.diagonal_integral_of_nonneg`
in `Chowla/Weighted/DiagonalLimit.lean` gives integrability and

$$
\int_0^\infty \left\langle W\,\frac{U_x^2}{U}\right\rangle dt
\le \frac{316199}{544320}\,\sum_{a\in A} 2 d_a^2
< \frac{7}{12}\,\sum_{a\in A} 2 d_a^2
$$

where the final strict inequality assumes some $d_a\ne0$. For an
identically zero input we take the integrand to be zero. The direct
proof of the cosine minimum only uses a differential version at positive
shifts. It avoids all improper time integrals.

## 1. Two spatial identities

Start with $U>0$. Write $X=U_x$, $L=U_{xx}$, $Z=U_{xxx}$, $D=U_{xxxx}$
and $B=X^2/U$. In particular $U_t=L$ and $X_t=Z$. Define

$$
Y=t\left(\frac{XL}{U}-\frac{X^3}{U^2}+\frac{Z}{3}\right),
\qquad P=\frac{X^3}{U},\qquad
Q=\frac{X^2 Z}{U}+\frac{X^3 L}{U^2}-\frac{X^5}{U^3}.
$$

Differentiating these expressions gives

$$
\partial_x P=3BL-B^2,
$$

$$
t^2 BD=t^2\partial_x Q
-\partial_t\left(\frac{t^2B^2}{2}\right)+tB^2
+\frac{t^2 Z^2}{3}-3Y^2.
$$

The last identity retains the spatial divergence explicitly. Its
integral will vanish by periodicity. For the time divergence the sign
at the terminal time matters.

## 2. Completing two squares

Take the first two time modes of the paper at the ratio $r=1/3$.
Their contribution is $2r t L+2r^2(tL+t^2 D)$. This gives the residual

$$
R=W-U-\frac89 tL-\frac29 t^2D.
$$

Multiply this identity by $B$. Replace $t^2 BD$ using the second
spatial identity. For parameters $s,\eta$ with $\eta>0$, use

$$
-\frac23Y^2=\frac{4s}{3}XY+\frac{2s^2}{3}X^2
-\frac23(Y+sX)^2,
\qquad
BR=\eta t B^2+\frac{R^2}{4\eta t}
-\eta t\left(B-\frac{R}{2\eta t}\right)^2.
$$

The identity $XY=tBL-tB^2+tXZ/3$ shows that the coefficient of
$tBL$ is $8/9+4s/3$. Replace $BL$ by $(\partial_xP+B^2)/3$.
The resulting coefficient of $tB^2$ is

$$
\frac{14}{27}-\frac{8s}{9}+\eta.
$$

The rational choice $s=11/18$ and $\eta=2/81$ makes this coefficient
zero. Dropping the two nonpositive squares now gives

$$
WB\le
\underbrace{\frac{607}{486} X^2+\frac{22}{81}tXZ
 +\frac{2}{27}t^2 Z^2+\frac{81}{8t}R^2}_{\mathcal Q}
 +\partial_x\left(\frac{46}{81}tP+\frac29 t^2Q\right)
 -\partial_t\left(\frac19 t^2 B^2\right).
$$

`Chowla.Diagonal.local_estimate` checks this by clearing the positive
denominators and verifying the polynomial identity. The lemmas
`flux_deriv` and `correction_deriv` verify the derivatives separately.
After integration in space we have

$$
\langle WB\rangle\le \langle\mathcal Q\rangle-
 \frac{d}{dt}\left\langle\frac19t^2B^2\right\rangle .
$$

## 3. A finite primitive for the residual

Put $y=a^2t$. On a single frequency the residual has cosine coefficient
$2d_a e^{-y} r(y)$, where

$$
r(y)=e^{-y}-1+\frac89 y-\frac29 y^2.
$$

The sine and cosine orthogonality formulas give

$$
\langle\mathcal Q\rangle
=\sum_{a\in A} 2d_a^2 a^2 \left[e^{-2y}
\left(\frac{607}{486}-\frac{22}{81}y+\frac{2}{27}y^2+
\frac{81}{8}\frac{r(y)^2}{y}\right)\right]_{y=a^2t}.
$$

In $r(y)^2/y$, the only remaining nonpolynomial quotient is
$(1-e^{-y})^2/y$. The lemma `Chowla.simpson` proves the inequality

$$
6(1-e^{-y})\le y(1+4e^{-y/2}+e^{-y}), \qquad y\ge0.
$$

For a short proof put $z=y/2$ and multiply by $e^{2z}/2$. The
difference becomes $F(z)=(z-3)e^{2z}+4ze^z+z+3$.
One has $F''(z)=4e^z G(z)$ for $G(z)=(z-2)e^z+z+2$, and
$G''(z)=ze^z$. Both functions and their first derivatives vanish
at zero. Two successive applications of monotonicity prove the claim.

Apply this inequality to the quotient and expand the remaining terms.
The result, including the common factor $e^{-2y}$, is bounded above by

$$
\begin{aligned}
C(y)={}&e^{-2y}
\left(\frac{y^3}{2}-\frac{106y^2}{27}+
 \frac{1981y}{162}-\frac{58567}{3888}\right)\\
&+\frac{27}{4}e^{-5y/2}
+\left(18-\frac92y\right)e^{-3y}
-\frac{27}{4}e^{-7y/2}-\frac{27}{16}e^{-4y}.
\end{aligned}
$$

Every term is a polynomial times a decaying exponential. To obtain
a primitive for $-C$, replace each $p(y)e^{-\lambda y}$ by

$$
e^{-\lambda y}\sum_{j=0}^{\deg p}
\frac{p^{(j)}(y)}{\lambda^{j+1}} .
$$

Call the resulting function $M$. In `Chowla/Modal.lean`, `cost_bound`
establishes the majorization by $C$, `mode_deriv` proves $M'=-C$,
and `mode_limit` gives $M(\infty)=0$. The nonnegativity of $C$ follows
from the lower bound, since its quadratic term is positive and the
remaining term is a square with a positive coefficient. Thus $M\ge0$.
The value $M(0)=316199/544320$ is exact.

## 4. The potential and its endpoints

Set

$$
\mathcal E(t)=\sum_{a\in A}2d_a^2 M(a^2t)
 +\left\langle\frac{t^2 U_x^4}{9 U^2}\right\rangle.
$$

Both terms are nonnegative. For strictly positive initial data the
second summand is continuous down to zero and vanishes there. The
differential estimate `Chowla.Weighted.diagonal` reads

$$
\left\langle W\frac{U_x^2}{U}\right\rangle
\le -\mathcal E'(t),\qquad t>0.
$$

It implies a uniform bound on every finite time integral, hence the
integrability and bound on the positive half-line. For nonnegative data
we add $1/(n+1)$ to $K$. Except for the identically zero polynomial,
strict positivity at positive times follows from the full support of the
Gaussian transition kernel. The spatial averages converge for every
$t>0$ by continuity on compact sets. Fatou's lemma then gives the same
bound. `Chowla/Weighted/DiagonalLimit.lean` verifies this passage.

