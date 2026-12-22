# Dimension bound for two quadratic generators

Let $X,Y$ be units in an algebra over a field. Suppose each satisfies a monic polynomial of degree two and $(XY)^m=1$ for a positive integer $m$. Lean verifies that the unital algebra they generate has dimension at most $2m$. The proof gives the spanning family $Z^j,Z^jX$ for $0\le j<m$, where $Z=XY$. This makes the finite-dimensional obstruction for two quadratic generators quantitative. [Mazurov’s Kourovka question](https://arxiv.org/html/1401.0300v52#p857.1) · [Prior eigenspace argument](https://github.com/lean4human/L4H-20261217-171812-3723-FreeActionPrimeExponentCyclic/issues/2#issuecomment-7875230227)

Write $X^2=aX+b$ and $Y^2=cY+d$. The relation for $X$ reduces $Z^jX^2$. For the other generator, $Y=c+dY^{-1}$ and $Y^{-1}=Z^{-1}X$, so multiplying $Z^j$ on the right by $Y$ gives a linear combination of $Z^j$ and $Z^{j-1}X$. Also $Z^jXY=Z^{j+1}$. Thus the span contains $1$ and is stable under right multiplication by both generators. It contains their algebra. Reduction of exponents modulo $m$ gives the bound.

For a check at $m=3$, take the group algebra of $S_3$ with $X=(0\,1)$ and $Y=(1\,2)$. Both squares are the identity. With composition acting from right to left, the tuples of images for $1,Z,Z^2,X,ZX,Z^2X$ are $(0,1,2)$, $(1,2,0)$, $(2,0,1)$, $(1,0,2)$, $(2,1,0)$ and $(0,2,1)$. They are the six different group-algebra basis vectors, so the dimension bound is attained for these quadratic relations.

## Vanishing norm of the product

If $Z$ has period $m\ge2$ and its sum of powers from zero through $m-1$ is zero, Lean verifies the sharper dimension bound $2(m-1)$. The norm relation writes the last power as minus the sum of earlier powers. Multiplying that relation on the right by $X$ eliminates the corresponding terminal vector too. For the fixed-point-free representation this uses the standard norm identity for a nonidentity product.

The bound is attained at $m=3$ in the rational two-by-two matrix algebra. Take $X$ with rows $(0,1),(1,0)$ and $Z$ with rows $(0,-1),(1,-1)$. Put $Y=XZ$, whose rows are $(1,-1),(0,-1)$. Direct multiplication gives $X^2=Y^2=1$, $XY=Z$, $Z^3=1$ and $1+Z+Z^2=0$. The matrix of row-by-row entries of $1,Z,X,ZX$ has determinant minus three, so these four elements are independent.

## Verification

Run `lean --trust=0 -DwarningAsError=true QuadraticPairSpan.lean` with Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The audits list `propext`, `Classical.choice` and `Quot.sound`. The general fixed-point-free action question remains open. Original files in this directory are available under CC BY 4.0. [Frozen target](../../lean/targets/proposition/Target.lean) · [License](https://creativecommons.org/licenses/by/4.0/)
