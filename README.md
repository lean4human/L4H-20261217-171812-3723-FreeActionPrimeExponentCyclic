# Groups of prime exponent acting freely on a nontrivial abelian group

## Original statement

Let $G$ be a group of prime exponent acting by automorphisms on a nontrivial abelian group $A$. If no nonidentity element of $G$ fixes a nonidentity element of $A$, must $G$ be cyclic?

## Source or original work

V. D. Mazurov posed Problem 17.69 in the Kourovka Notebook. His Problem 16.54 defines the term free. Bespoke Labs supplies the ConjectureBench record.

## Definitions and assumptions

The exponent is the least positive integer $m$ with $g^m=1$ for every $g\in G$. The action is a group homomorphism $\rho:G\to\mathrm{Aut}(A)$. In Mazurov's terminology it is free if $\rho(g)(a)\ne a$ whenever $g\ne 1$ and $a\ne 1$. Neither group is assumed finite.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Kourovka problem 17.69 (main)

https://raw.githubusercontent.com/bespokelabsai/conjecture-bench/8d494791ace5894b860585d67ba8e69dbfed6376/problems/extended-catalog/kourovka-notebook/kourovka-main-17-069.json

File SHA-256: 88b81388efe7a139596b7e2504edd64d54c67321a1da97f7d5d18886c6d6f8cb

ConjectureBench, kourovka-main-17-069, statement.text, lines 1 and 2 before the signature

Let G be a group of prime exponent acting freely on a non-trivial abelian
group. Is G cyclic?
