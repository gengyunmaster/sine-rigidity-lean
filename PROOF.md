# A Human-Readable Proof of Sine Rigidity

## 1. Statement and formalization

Let \(f:\mathbb R\to\mathbb R\) be Lebesgue measurable and bounded by \(1\) in the
\(L^\infty\) norm. Use the Fourier convention
\[
\widehat\varphi(\xi)=\int_{\mathbb R}\varphi(x)e^{-ix\xi}\,dx
\]
for Schwartz functions. If the distributional Fourier transform of \(f\) is supported
in \([-1,1]\), and if \(f\) has derivative \(1\) at \(0\), then
\[
f(x)=\sin x\qquad\text{for almost every }x.
\]
If \(f\) is continuous, the equality holds for every \(x\).

The main formal theorems are `Sine.sine_rigidity` and
`Sine.sine_rigidity_of_continuous` in `proof/Proof/SineRigidity.lean`. The first has the
following form:

```lean
theorem sine_rigidity {f : ℝ → ℝ}
    (hfm : AEStronglyMeasurable f volume)
    (hfb : ∀ᵐ x, ‖f x‖ ≤ 1)
    (hf : IsUnitBandlimited fun x => (f x : ℂ))
    (hder : HasDerivAt f 1 0) :
    ∀ᵐ x : ℝ, f x = Real.sin x
```

Here `AEStronglyMeasurable` expresses measurability up to null sets, the almost-everywhere
norm bound is the \(L^\infty\) hypothesis, and `HasDerivAt f 1 0` is exactly \(f'(0)=1\).
The spectral hypothesis is expanded in Section 2.

The proof has two largely independent parts:

1. Reconstruct an entire representative \(F\) of \(f\), prove the optimal exponential
   envelope \(|F(z)|\leq e^{|\operatorname{Im}z|}\), and transfer the real-valued and
   derivative conditions to \(F\).
2. Prove that an entire function with these properties is \(\sin z\), using finite Riesz
   interpolation, an equality case, and Liouville's theorem.

## 2. Fourier conventions and the spectral hypothesis

For a Schwartz function \(\psi\), the unit-frequency forward transform is written as
\[
(\mathcal F_1\psi)(t)=\int_{\mathbb R}\psi(x)e^{-itx}\,dx.
\]
The inverse used in the Lean development is
\[
(\mathcal F_1^{-1}\psi)(s)=\frac1{2\pi}\int_{\mathbb R}\psi(x)e^{isx}\,dx.
\]
Their implementation and inverse identity are in `proof/Proof/UnitFourier.lean`.
Mathlib's standard real Fourier transform contains a factor \(2\pi\); continuous linear
rescaling converts it to these formulas.

The Lean definition `IsUnitBandlimited f` states
\[
\int_{\mathbb R}f(t)(\mathcal F_1\psi)(t)\,dt=0
\]
for every Schwartz \(\psi\) whose topological support lies outside \([-1,1]\).
By the Parseval identity, this is the test-function form of the statement that the
unit-frequency distributional Fourier transform of \(f\) vanishes outside \([-1,1]\).
It is the formulation used directly by the reconstruction argument.

Almost-everywhere modifications do not change this hypothesis. The final theorem first
replaces \(f\) by
\[
g(x)=\max\{-1,\min\{1,f(x)\}\}.
\]
Then \(g=f\) almost everywhere, \(|g(x)|\leq1\) for every \(x\), and \(g\) retains the
required measurability and spectral hypotheses. This normalization lets the integral
estimates use a pointwise bound. The original \(f\) is recovered at the end by
almost-everywhere equality.

For simplicity, the remainder of this report writes \(f\) for this normalized function
and identifies it with its complexification when necessary.

## 3. Reconstruction by a smooth frequency cutoff

### 3.1 A cutoff with a margin

For \(B>1\), choose a smooth real cutoff \(\chi_B\) such that
\[
\chi_B(s)=1\quad(|s|\leq r_B),\qquad
\chi_B(s)=0\quad(|s|\geq B),
\qquad r_B=\frac{1+B}{2}.
\]
It is a radial `ContDiffBump`, viewed as a complex-valued function. Rather than stopping
at the boundary of its closed support, the proof integrates over \([-R_B,R_B]\), where
\[
R_B=2B-1>B.
\]
Consequently \(\chi_B\), its first derivative, and the associated derivative density all
vanish at the integration endpoints. The details are in `proof/Proof/BandCutoff.lean`.
The extra margin is also what makes the final exponential exponent arbitrarily close
to \(1\).

Define the compactly supported entire kernel
\[
K_B(w)=\int_{-R_B}^{R_B}\chi_B(s)e^{-isw}\,ds,\qquad w\in\mathbb C,
\]
and the smooth convolution
\[
F_B(z)=\frac1{2\pi}\int_{\mathbb R}f(t)K_B(t-z)\,dt.
\]
These correspond to `smoothKernel` and `smoothConvolution` in
`proof/Proof/SmoothConvolution.lean`.

### 3.2 The cutoff does not change distribution pairings

For a frequency test function \(\eta\), consider the residual
\[
\eta-\chi_B\eta.
\]
It vanishes in a neighborhood of \([-1,1]\), so the bandlimit hypothesis gives
\[
\int f\,\mathcal F_1(\eta-\chi_B\eta)=0.
\]
Taking \(\eta=\mathcal F_1^{-1}\varphi\) for a physical-space Schwartz function \(\varphi\)
therefore yields
\[
\int f(t)\varphi(t)\,dt
 =\int f(t)\,\mathcal F_1(\chi_B\mathcal F_1^{-1}\varphi)(t)\,dt.
\]
This is the content of `spectralResidual_pairing` and `pairing_eq_cutoff` in
`proof/Proof/SpectralResidual.lean`.

Expanding the two Fourier integrals and applying Fubini gives
\[
\mathcal F_1(\chi_B\mathcal F_1^{-1}\varphi)(t)
 =\frac1{2\pi}\int_{\mathbb R}\varphi(x)K_B(t-x)\,dx.
\]
A second Fubini exchange then shows
\[
\int f(t)\varphi(t)\,dt
 =\int \varphi(x)F_B(x)\,dx.
\]
The two required product-integrability arguments are proved separately in
`proof/Proof/BoundedKernelFubini.lean` and
`proof/Proof/FrequencySpaceFubini.lean`; the transform calculation is in
`proof/Proof/CutoffKernel.lean`, and the resulting pairing identity is in
`proof/Proof/ConvolutionPairing.lean`.

Since this identity holds for every compactly supported smooth test function,
\[
f(x)=F_B(x)\qquad\text{for almost every real }x.
\]
This is `ae_smoothConvolution_eq`, specialized to the standard cutoff as
`ae_bandConvolution_eq`.

### 3.3 Entireness and exponential growth

Differentiation under the integral proves that \(F_B\) is entire. For the derivative,
the density \(\chi_B(s)\) is replaced by \(is\chi_B(s)\). The compactly supported
Schwartz factor supplies integrability, and quadratic decay of the kernel supplies a
local integrable dominator.

The decay estimate comes from two integrations by parts. Writing
\[
A_0=\int_{-R_B}^{R_B}|\chi_B(s)|\,ds,\qquad
A_2=\int_{-R_B}^{R_B}|\chi_B''(s)|\,ds,
\]
the endpoint conditions imply
\[
|K_B(w)|\leq
 \frac{4(A_0+A_2)e^{R_B|\operatorname{Im}w|}}
 {(1+|\operatorname{Re}w|)^2}.
\]
The finite-interval Fourier–Laplace estimates are developed in
`proof/Proof/FiniteTransform.lean`, `proof/Proof/TransformIntegration.lean`,
`proof/Proof/TransformDecay.lean`, and `proof/Proof/TransformRealDecay.lean`.

Using \(|f|\leq1\) and
\[
\int_{\mathbb R}\frac{dt}{(1+|t-c|)^2}\leq\pi,
\]
we obtain
\[
|F_B(z)|\leq2(A_0+A_2)e^{R_B|\operatorname{Im}z|}.
\]
This is `norm_smoothConvolution_le`.

### 3.4 One representative and the optimal envelope

On the real line, continuity upgrades the almost-everywhere bound to
\[
|F_B(x)|\leq1\qquad(x\in\mathbb R).
\]
If \(B,D>1\), the two continuous functions \(F_B\) and \(F_D\) agree almost everywhere
on the real line, hence at every real point. The identity theorem for analytic functions,
applied at an accumulation point of the real line, gives \(F_B=F_D\) on all of
\(\mathbb C\). The canonical representative `entireRepresentative f` is obtained by
fixing \(B=2\); call it \(F\).

Given \(\varepsilon>0\), choose \(B=1+\varepsilon/4\). Then
\[
R_B=2B-1=1+\frac{\varepsilon}{2}<1+\varepsilon.
\]
Since \(F_B=F\), there is a constant \(C_\varepsilon>0\) such that
\[
|F(z)|\leq C_\varepsilon e^{(1+\varepsilon)|\operatorname{Im}z|}.
\]
The proof may take \(C_\varepsilon=1+2(A_0+A_2)\); the added \(1\) merely ensures
strict positivity.

It remains to remove both \(C_\varepsilon\) and \(\varepsilon\). For the upper
half-plane, fix \(\varepsilon>0\), put \(a=1+\varepsilon\), and consider
\[
G(w)=F(iw)e^{-aw}.
\]
The approximate exponential bound makes \(G\) bounded in the closed right half-plane,
while the real-axis bound for \(F\) makes \(G\) bounded by \(1\) on the imaginary axis.
The Phragmén–Lindelöf principle therefore gives \(|G(w)|\leq1\) throughout the right
half-plane. Evaluating at \(w=-iz\) yields
\[
|F(z)|\leq e^{(1+\varepsilon)\operatorname{Im}z}
\qquad(\operatorname{Im}z\geq0).
\]
Let \(\varepsilon\downarrow0\). Applying the same argument to \(F(-z)\) handles the lower
half-plane, so
\[
\boxed{|F(z)|\leq e^{|\operatorname{Im}z|}.}
\]
This step is `unit_envelope_of_approx` in `proof/Proof/ExponentialEnvelope.lean`; its
application to the canonical representative is in
`proof/Proof/EntireRepresentative.lean`.

## 4. Rigidity of the entire representative

### 4.1 Finite Riesz interpolation

Assume now only that \(F\) is entire, satisfies the optimal envelope above, and has
\(F'(0)=1\). For \(n\geq1\), use the finite cosine-zero set
\[
A_n=\{a_k=(k+\tfrac12)\pi:-n\leq k<n\}.
\]
Every \(a\in A_n\) is real and satisfies \(|a|<n\pi\), \(\cos a=0\), and
\(|\cos'a|=1\). These facts are formalized in `proof/Proof/CosineNodes.lean`.

For a finite set \(A\) of cosine zeros, define the regularized quotient
\[
Q_A(z)=\frac{F(z)}{\cos z}
 -\sum_{a\in A}\frac{F(a)/\cos'a}{z-a}.
\]
The apparent singularities at points of \(A\) cancel. The Lean implementation uses
`dslope` to define the removable values and proves differentiability explicitly in
`proof/Proof/RegularizedQuotient.lean`. At the origin,
\[
Q_A'(0)=F'(0)+\sum_{a\in A}\frac{F(a)}{\cos'a\,a^2}.
\]

Let \(r=n\pi\). On the circle \(|z|=r\), an elementary estimate gives
\[
e^{|\operatorname{Im}z|}\leq8|\cos z|.
\]
For \(|\operatorname{Im}z|\geq1\), this follows from the exponential formula for
cosine. Near the real axis, the distance from \(|\operatorname{Re}z|\) to \(n\pi\) is at
most \(1\), which gives a uniform positive lower bound for \(|\cos z|\). The full proof
is in `proof/Proof/ContourBounds.lean`.

Cauchy's derivative formula applied to \(Q_{A_n}\), together with the vanishing of the
weighted pole integrals, therefore yields the finite interpolation estimate
\[
\left|F'(0)+\sum_{a\in A_n}\frac{F(a)}{\cos'a\,a^2}\right|
 \leq\frac8{n\pi}.
\]
This is `bernstein_finite_residue_estimate` in `proof/Proof/Interpolation.lean`;
`proof/Proof/PoleIntegral.lean` evaluates the required contour integrals.

### 4.2 Equality at every cosine zero

For \(a\in A_n\), define
\[
c_a=\frac{F(a)}{\cos'a},\qquad
\delta_a=\operatorname{Re}\frac{c_a}{a^2}+|a|^{-2}.
\]
The envelope gives \(|F(a)|\leq1\), so \(|c_a/a^2|\leq|a|^{-2}\) and hence
\(\delta_a\geq0\).

Apply the finite estimate both to \(F\) and to sine. At a cosine zero,
\[
\frac{\sin a}{\cos'a\,a^2}=-|a|^{-2}.
\]
Comparing the real parts of the two estimates and using \(F'(0)=1\) gives
\[
\sum_{a\in A_n}\delta_a\leq\frac{16}{n\pi}.
\]
Every fixed cosine zero belongs to \(A_n\) for all sufficiently large \(n\). Since all
terms are nonnegative, its individual deficit is at most \(16/(n\pi)\), and letting
\(n\to\infty\) shows \(\delta_a=0\).

Thus
\[
\operatorname{Re}\frac{c_a}{a^2}=-|a|^{-2},
\qquad
\left|\frac{c_a}{a^2}\right|\leq|a|^{-2}.
\]
Equality in these bounds forces the imaginary part to vanish, so
\[
\frac{F(a)}{\cos'a\,a^2}=-|a|^{-2}
 =\frac{\sin a}{\cos'a\,a^2}.
\]
Therefore
\[
\boxed{F(a)=\sin a\quad\text{whenever }\cos a=0.}
\]
The deficit argument is in `proof/Proof/NodeEquality.lean`.

### 4.3 Liouville's theorem and exclusion of cosine

Set \(G=F-\sin\). It vanishes at every cosine zero, so
\[
H(z)=\frac{G(z)}{\cos z}
\]
has only removable singularities and extends to an entire function. Both \(F\) and sine
have the unit exponential envelope, hence \(|G(z)|\leq2e^{|\operatorname{Im}z|}\).
On every circle \(|z|=n\pi\), the cosine lower bound gives
\[
|H(z)|\leq16.
\]
The maximum modulus principle on the enclosed disks, followed by \(n\to\infty\), shows
that \(H\) is bounded on \(\mathbb C\). Liouville's theorem makes it a constant \(c\), and
\[
F(z)=\sin z+c\cos z.
\]
This is `exists_eq_sin_add_cos_of_extremal` in `proof/Proof/EntireRigidity.lean`.

The reconstruction also gives \(F(x)\in\mathbb R\) and \(|F(x)|\leq1\) for every real
\(x\). At \(x=0\), reality implies \(c\in\mathbb R\). For
\[
x_0=\frac\pi2-\arctan c,
\]
we have
\[
F(x_0)=\sin x_0+c\cos x_0=\sqrt{1+c^2}.
\]
The bound \(|F(x_0)|\leq1\) forces \(c=0\). Consequently
\[
\boxed{F(z)=\sin z\quad(z\in\mathbb C).}
\]
This final exclusion is `entire_eq_sin_of_real_extremal` in
`proof/Proof/RealRigidity.lean`.

## 5. Transferring reality and the derivative to the representative

Two details are essential because the original function is only an almost-everywhere
representative.

For reality, \(f(x)=F(x)\) almost everywhere and \(f\) is real-valued, so
\(\operatorname{Im}F(x)=0\) almost everywhere on the real line. The imaginary part of
the continuous representative is continuous; a continuous function vanishing almost
everywhere with respect to Lebesgue measure vanishes everywhere.

For the derivative, let
\[
S=\{x\in\mathbb R:f(x)=F(x)\}.
\]
Lebesgue almost-everywhere equality implies that \(S\) is dense. Both \(f\) and the
real restriction of \(F\) are continuous at \(0\), so taking limits along \(S\) first
shows \(f(0)=F(0)\). The difference quotients based at \(0\) therefore agree at every
point of \(S\setminus\{0\}\). This punctured set is still dense near \(0\). Taking limits
along it transfers the derivative value \(1\) from \(f\) to the real restriction of \(F\).
Complex differentiability identifies this with the complex derivative \(F'(0)\).

This argument is fully formalized as `hasDerivAt_zero_of_ae_eq` in
`proof/Proof/AETransfer.lean`. It does not assume local pointwise equality near \(0\).

Finally, \(F(x)=\sin x\) and \(f(x)=F(x)\) almost everywhere give
\(f(x)=\sin x\) almost everywhere. If \(f\) is continuous, two continuous functions that
agree almost everywhere agree everywhere, proving `sine_rigidity_of_continuous`.

## 6. Verification and source map

Run the verification from the `proof` directory:

```bash
lake build
lake env lean Audit.lean
```

`Audit.lean` prints the signatures of both main theorems and their axiom dependencies.
The audited dependencies are exactly

```text
[propext, Classical.choice, Quot.sound]
```

These are Lean's standard logical axioms. The project contains no `sorry`, `admit`, or
project-specific mathematical axioms.

A reading order for the main formal source is:

1. `Proof/UnitFourier.lean` and `Proof/SpectralResidual.lean`: Fourier conventions and
   the spectral vanishing argument.
2. `Proof/FiniteTransform.lean`, `Proof/TransformRealDecay.lean`, and
   `Proof/SmoothConvolution.lean`: entire kernels, decay, and convolution bounds.
3. `Proof/ConvolutionPairing.lean` and `Proof/ConvolutionAEEq.lean`: recovery of the
   input function from its test-function pairings.
4. `Proof/BandCutoff.lean` and `Proof/EntireRepresentative.lean`: the standard cutoff,
   independence of the cutoff, and the optimal envelope.
5. `Proof/Interpolation.lean`, `Proof/NodeEquality.lean`, and
   `Proof/EntireRigidity.lean`: finite interpolation, the equality case, and Liouville
   rigidity.
6. `Proof/AETransfer.lean` and `Proof/SineRigidity.lean`: derivative transfer and the
   final almost-everywhere and pointwise theorems.
