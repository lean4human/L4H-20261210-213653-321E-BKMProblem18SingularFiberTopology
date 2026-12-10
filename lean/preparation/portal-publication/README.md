# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Topology of the Singular Fibers in Bolsinov–Konyaev–Matveev Problem 18

## Original statement

    Describe the topology of the singular fibers containing critical points of the momentum map $\Phi=(h,f)$ in the region $w^2-4z<0$ from Problem 17.
    
    For every admissible $c$ and every such critical point $x_*$, show that the full fiber $\Phi^{-1}(\Phi(x_*))$ in this phase domain is homeomorphic to two real planes joined at a single point. The homeomorphism sends $x_*$ to their common point. Equivalently, use the model $(\mathbb C\times\{0\})\cup(\{0\}\times\mathbb C)$ with its subspace topology.

## Source or original work

    Alexey V. Bolsinov, Andrey Yu. Konyaev, and Vladimir S. Matveev. Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry. arXiv:2611.39065v1, 2026. Section 4.3, page 32, Problem 18, first sentence.

## Definitions and assumptions

    Use the two-degree-of-freedom system of Section 4.3 with $N=2$, $n=d=1$ and $m(\lambda)=\lambda$. Let $c$ be a real monic quintic with five distinct real roots and $c(0)>0$. The base domain is $U=\{(w,z)\in\mathbb R^2:w^2-4z<0\}$ and the real phase space is $T^*U$. Write $p_w,p_z$ for the real cotangent coordinates.
    
    Set
    $$
    M=\begin{pmatrix}-w&1\\-z&0\end{pmatrix},\qquad
    c(M)M^{-1}=g_1 M+g_2 I.
    $$
    Here $z>0$ on $U$. The momentum map is $\Phi=(h,f)=(h_0+g_1,f_0-g_2)$, with
    $$
    h_0=\frac{2p_wp_z+wp_z^2}{2},\qquad
    f_0=\frac{-p_w^2-2wp_wp_z+(z-w^2)p_z^2}{2}.
    $$
    A point $x_*$ is critical when $\operatorname{rank}d\Phi_{x_*}<2$.
    
    Equivalently, put $\lambda=(-w+i\sqrt{4z-w^2})/2$ and $p=-p_w+\bar\lambda p_z$. These give real smooth coordinates $(\lambda,p)$ on $\mathbb H\times\mathbb C$, where $\mathbb H=\{\lambda\in\mathbb C:\operatorname{Im}\lambda>0\}$. The map is defined by $\lambda h-f=p^2/2+c(\lambda)/\lambda$, with $h,f\in\mathbb R$. Write $R=p^2/2+c(\lambda)/\lambda$. Then $h=\operatorname{Im}R/\operatorname{Im}\lambda$ and $f=(\operatorname{Re}\lambda)h-\operatorname{Re}R$. Every fiber carries the subspace topology.
