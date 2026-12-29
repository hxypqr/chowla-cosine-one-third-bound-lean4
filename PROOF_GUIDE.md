# From the manuscript to the Lean proof

The target is the minimum estimate in *A cube-root bound for Chowla's cosine problem* by Xiyu Hu. The Lean proof follows the direct constant-cutoff argument in Section 6.1. For the estimate at two heat times it uses a local sum of squares and an elementary scalar majorant. [DIAGONAL.md](DIAGONAL.md) gives that calculation separately.

## 1. Circle and heat normalization

Write $\langle f\rangle=(2\pi)^{-1}\int_0^{2\pi}f(x)\,dx$. Define

$$
U(t,x)=K+2\sum_{a\in A}e^{-a^2t}\cos(ax),
\qquad W=U(2t,\cdot),\qquad X=U_x(t,\cdot),\quad G=U_x(2t,\cdot).
$$

The factor two corresponds to the two frequencies $\pm a$. The public theorem uses period one, so $U(0,x)=K+2C_A(x/(2\pi))$. The period change also rescales time. In radians $U_t=U_{xx}$.

Start with $U(0,x)\ge0$. Its mean is $K$ and its cosine coefficient at any $a\in A$ is $1$, so $K\ge1$. Temporarily increase the shift. Now $K>1$ and the initial data have a strictly positive lower bound. The Gaussian formula in [Positivity.lean](Chowla/Positivity.lean) preserves that bound for all nonnegative times. The original shift is recovered by taking a right limit of a polynomial inequality.

For $P f=U(t,\cdot)*f$ and $h=K^2-K$ one has

$$
P U=W+h,\qquad P X=G,\qquad \langle f P f\rangle\ge0.
$$

The proof expands the real sine and cosine coefficients and applies trigonometric orthogonality to finite sums. The test functions in these identities are continuous. This suffices for the cutoff used below.

## 2. The three-phase comparison

Set $\psi=UX/(U+h)$ and $e=\psi-X$. For $z=-x-y$ integrate the nonnegative expression

$$
U(x)U(y)U(z)\left(\frac{\psi(x)}{U(x)}
+\frac{\psi(y)}{U(y)}+\frac{\psi(z)}{U(z)}\right)^2.
$$

Cyclic invariance makes the three diagonal terms equal. The cross terms acquire a minus sign because $\psi$ is odd. The project proves the required changes of variables and the interchange of integrals. Together with positivity on $e$, the result is

$$
2\langle XG\rangle+4\langle eG\rangle
\le 2\langle\psi P\psi\rangle
\le \left\langle(W+h)\frac{\psi^2}{U}\right\rangle.
$$

Keep the sign of the tangent error and use $h\psi^2/U=-e\psi$. Completing the square gives

$$
-e(X+4G)-e^2
\le \frac{(X+4G)^2}{172}+42e^2.
$$

The difference is $(X+4G+86e)^2/172$. Since $W\ge0$ and $\psi^2\le X^2$, this proves

$$
\frac{84}{43}\langle XG\rangle
\le \left\langle W\frac{X^2}{U}\right\rangle
+\frac{\langle X^2\rangle}{172}
+\frac{4}{43}\langle G^2\rangle+42\langle e^2\rangle.
$$

## 3. One monotonicity argument

The three remaining spectral energies are

$$
L_p(t)=\sum_{a\in A}\frac{2}{p}e^{-pa^2t},\qquad p=2,3,4.
$$

Their negative derivatives are $\langle X^2\rangle,\langle XG\rangle,\langle G^2\rangle$, respectively. The heat equation and periodic integration by parts give the exact identity

$$
C(t)=\langle hU-h^2\log(1+U/h)\rangle,\qquad
-C'(t)=\langle e^2\rangle,\qquad 0\le C(0)\le hK .
$$

The potential $C$ is nonnegative at all times. Write $D$ for the nonnegative diagonal potential from [the two-time calculation](DIAGONAL.md). Its derivative and endpoint obey

$$
-D'(t)\ge\left\langle W\frac{X^2}{U}\right\rangle,\qquad
D(0)=2N\frac{316199}{544320}.
$$

Consequently the function

$$
D+\frac{L_2}{172}+\frac{4L_4}{43}+42C-\frac{84L_3}{43}
$$

is decreasing. It is bounded below at time $t$ by $-84L_3(t)/43$, which tends to zero because $a>0$ for all frequencies. Thus its value at zero is nonnegative. Inserting $L_p(0)=2N/p$ gives

$$
\frac54 N\le D(0)+42C(0),\qquad
N\le 477(K^2-K)K.
$$

The last bound passes to the original shift by continuity. If the cosine polynomial were everywhere greater than $-N^{1/3}/16$, the choice $K=N^{1/3}/8$ would give $N\le477N/512<N$. This proves the claimed negative value. Continuity on the compact quotient gives an actual minimizer, represented by a point of $[0,1)$.

## 4. Real coefficients and the signed error

For $d_a\ge0$ replace the amplitudes $2$ by $2d_a$. Let $S_j=\sum_{a\in A}d_a^j$, and set

$$
E(t,x)=2\sum_{a\in A}(d_a^2-d_a)e^{-2a^2t}\cos(ax).
$$

Now $PU=W+K^2-K+E$ and $PX$ has coefficients from $d_a^2$ at double time. For the upper estimate use $h=K^2$ and replace $W$ by $W+\max(E,0)$. The extra term is controlled by a signed version of the manuscript's Bellman function. For $x>0$ and arbitrary real $y$ set

$$
B_b(x,y)=
\begin{cases}
x^2/2+(b-1)y^2 & y\le x,\\
-x^2/2+b y^2+2xy\log(x/y) & y>x.
\end{cases}
$$

The two branches agree through two derivatives at $x=y>0$. Their Hessian gives

$$
B_{xx}p^2+3B_{xy}pq+2B_{yy}q^2\ge \max(y,0)p^2/x .
$$

This is verified at both $b=4$ and $b=7/4$. The latter is the curvature constant from the paper. The mixed term is therefore paid for by the negative derivative of the nonnegative energy

$$
M(t)=\frac{\langle B_b(U,\rho E)\rangle-K^2/2}{\rho},
\qquad
M(0)\le S_2/\rho+2b\rho\sum_a(d_a^2-d_a)^2.
$$

## 5. The two weighted estimates

The same lifetime comparison uses $L_p(0)=2S_p/p$. In the first weighted argument take $(b,\rho)=(4,40)$. Young's inequality, applied separately to the two cutoff errors, gives

$$
\frac43 S_3 \le \frac76 S_2 + M(0)+\frac{S_2+S_4}{48}+108K^3.
$$

For $0.99\le d_a\le1.01$, the mixed energy is at most $0.06S_2$. The remaining gap is at least $1/20$ per frequency, as proved in [Gap.lean](Chowla/Weighted/Gap.lean). Thus $N\le2160K^3$, and the coefficient in the minimum bound can be taken to be $1/26$.

For the wider interval take $(b,\rho)=(7/4,13)$. The comparison becomes

$$
\frac43 S_3 \le \left(\frac76+\frac1{13}+\frac1{320}\right)S_2
+\frac1{640} S_4+\frac{91}{2}(S_4-2S_3+S_2)+1360K^3 .
$$

For nonzero coefficients rescale by $r=S_2/S_3$. The second and third moments of the new coefficients both equal $r^3S_3$. The ratio of their fourth to their second moment is $S_2S_4/S_3^2$. If this is at most $625/624$, the remaining gap is at least $r^3S_3/84$. Returning to the original units gives a negative value of depth at least $S_3^{1/3}/100$. The proof treats zero mass separately.

For $0<l\le d_a\le h$ the inequality $(d_a-l)(h-d_a)\ge0$, averaged with weights $d_a^2$, yields

$$
4lh\,S_2S_4\le(l+h)^2 S_3^2.
$$

Taking $h/l=13/12$ gives the required $625/624$. In particular $[0.96,1.04]$ works and the resulting bound is at least $N^{1/3}/105$.

## 6. Scope

The estimates for the minimum use only finite heat polynomials and a constant cutoff. The integrated diagonal lemma is also verified for every nonnegative initial polynomial of the indicated form, including arbitrary real amplitudes. The proof of the general critical negative-part integral, its moving cutoff, the Brownian maximal estimates and the later sharp integral bounds are outside this formalization.
