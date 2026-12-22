# Erdős Problem 629: explicit lower bounds for n(k)

n(k) is the least number of vertices of a bipartite graph that is not k-choosable: for some assignment of lists of k colours to the vertices there is no proper colouring that takes the colour of each vertex from its list.

**Theorem.** Let k ≥ 2 and let G be a bipartite graph with t vertices that is not k-choosable. Then there is an integer q ≥ k such that

1. 2·C(q,r) ≤ t·( C(q−k, r) + C(q−k, q−r) ) for every r with 0 ≤ r ≤ q, and
2. q·⌈(q−1)/(k−1)⌉ ≤ k·t.

**Corollary.** The second inequality leaves finitely many q for a given t, and trying them gives

| k | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|
| n(k) ≥ | **26** | **48** | **89** | **168** | **320** | **613** | **1181** |
| best lower bound for m(k) that we found | 23 | 32 (33) | 64 | 128 | 263 | 538 | |
| n(k) ≤ | 40 | 102 | 294 | 842 | 2400 (Proposition 2) | 4802 | |

Here m(k) is the least number of edges of a k-uniform hypergraph without property B. The value 33 for m(5) is claimed in the repository github.com/AyushAg1002/property-b-m5-lower33 (2026, not checked by us); the other values are from Grill and Linzmayer, Theorem 1, and m(4) = 23 is due to Östergård. As m(k) ≤ n(k) (Erdős, Rubin and Taylor), the third row was the best explicit lower bound for n(k) that we found. n(k) is not determined for any k ≥ 4, so Problem 629 stays open. For k = 2 the theorem gives n(2) ≥ 6, the exact value; for k = 3 it gives 12, less than the
known n(3) = 14.

## Proof

Let P and N be the two sides of G. Among all assignments L of k-element lists without a proper colouring from the lists, take one for which the number q of colours that occur is smallest. Let U be the set of these colours, |U| = q.

**(a) Any two colours x ≠ y of U lie together in some list.** Suppose not. Replace y by x in every list. No list contains both, so the lists still have k elements, and fewer colours occur. By the choice of L there is now a proper colouring C' from the new lists. Give each vertex v a colour C(v) ∈ L(v) that becomes C'(v) after the replacement. If C(v) = C(w) for adjacent v, w, then C'(v) = C'(w),
a contradiction. So C is a proper colouring from the lists L, a contradiction.

**(b) For every S ⊆ U there is a vertex v with v ∈ P and L(v) ∩ S = ∅, or with v ∈ N and L(v) ⊆ S.** Otherwise colour each vertex of P with a colour of its list in S and each vertex of N with a colour of its list outside S. Adjacent vertices are on different sides, so they get different colours.

**Inequality 1.** Let r ≤ q. For a vertex v ∈ P there are C(q−k, r) sets S ⊆ U with |S| = r and L(v) ∩ S = ∅. For v ∈ N there are C(q−k, r−k) = C(q−k, q−r) sets S with |S| = r and L(v) ⊆ S. By (b), C(q,r) ≤ |P|·C(q−k, r) + |N|·C(q−k, q−r). The same for q−r in place of r reads C(q,r) ≤ |P|·C(q−k, q−r) + |N|·C(q−k, r). Add the two.

**Inequality 2.** Let x ∈ U lie in d lists. By (a) each of the other q−1 colours lies in one of these lists together with x, and each list has k−1 places besides x. So d ≥ ⌈(q−1)/(k−1)⌉. The sum over all x counts every list k times.

Finally q ≥ k, since (b) with S = ∅ shows that there is a vertex, and its list lies in U. ∎

**The corollary.** Suppose t ≤ T. Inequality 2 gives q(q−1) ≤ k(k−1)T, so q is bounded. For each q from k to this bound one of the inequalities fails with t = T, and so for all t ≤ T (for the first one, r = ⌊q/2⌋ is enough in all cases of the table). `verify.py` does this in exact integer arithmetic. For k = 4 and T = 25: q ≥ 18 is impossible as 18·6 = 108 > 100, q = 17 as 17·6 = 102 > 100, and for q = 4, …, 16 the first inequality fails; the closest cases
are q = 15 and q = 16, where it says t ≥ 26.

## Proposition 2: composition

Write a complete bipartite graph with lists as a pair (𝒫,𝒩) of families of sets of colours. There is no colouring exactly if every set S of colours misses a member of 𝒫 or contains a member of 𝒩. One direction is (b). For the other, let S be the set of colours that a colouring uses on 𝒫: S meets every member of 𝒫, and no list of 𝒩 lies in S, because the colour used for it is not in S.

**Proposition 2.** Let (𝒫,𝒩) be such a pair with a-element lists and (𝒫',𝒩') one with b-element lists. Then n(ab) ≤ |𝒫|·|𝒫'|^a + |𝒩|·|𝒩'|^a.

*Proof.* Take a copy (𝒫'_i,𝒩'_i) of the second pair on its own set of colours U_i for each colour i of the first. For T ∈ 𝒫 take all unions ⋃_{i∈T} A_i with A_i ∈ 𝒫'_i, for T ∈ 𝒩 all unions ⋃_{i∈T} B_i with B_i ∈ 𝒩'_i. These lists have ab elements. Let S be a set of colours. For each i, S ∩ U_i misses some A_i ∈ 𝒫'_i or contains some B_i ∈ 𝒩'_i.
Let S* be the set of the i for which it contains some B_i. S* misses a member T of 𝒫 or contains a member T of 𝒩. In the first case S misses ⋃_{i∈T} A_i, in the second it contains ⋃_{i∈T} B_i. ∎

With a = 2, the three edges of a triangle on both sides, and the example of Hanson, MacGillivray and Toft with 20 + 20 lists for b = 4: n(8) ≤ 3·20² + 3·20² = 2400. This is at most a small gain: 2m(8) ≤ 2424, and the inequality n(k) ≤ m(k+1) stated at erdosproblems.com/629 (which we did not check) gives n(8) ≤ m(9) ≤ 2401.
The corresponding inequality m(ab) ≤ m(a)·m(b)^a for property B is classical (Abbott and Moser 1964).
This proposition is not formalised in Lean; `verify.py` tests it for a = b = 2 and checks the 20 + 20 example.

## What was known, and what is new

- The method is not new. Goldberg and Russell (see also Aglave, Amarnath, Shannigrahi and Singh, arXiv:1602.00218, and Grill and Linzmayer, arXiv:2403.05674) bound m(k) in the same way: random 2-colourings with classes of nearly equal size, together with the remark that in a smallest example any two vertices lie in a common edge. For n(k) a list blocks only one of the two monochromatic colourings of its colours, not both. This makes the counting
  bound twice as large. We did not find this written down for n(k).
- The working report on Problem 629 at erdosproblemaday.com uses (a), (b) and the count for q ≤ 10 to restrict a possible example with at most 39 vertices to 11 ≤ q ≤ 22. It does not state a lower bound for n(4).
- The public notes of sp4cerat (github.com/sp4cerat/Wunderlampe-, folder chromatic) give 23 ≤ n(4) ≤ 40.
- Upper bounds: n(k) ≤ k·n(k−2) + 2^k (Hanson, MacGillivray and Toft 1996) and n(k) ≤ 2m(k) (Erdős, Rubin and Taylor), with the known upper bounds 147, 1212, 2401 for m(6), m(8), m(9).
- For large k the bound tends to 2^k from above and is weaker than the order 2^k·(k/log k)^{1/2} that follows from Radhakrishnan and Srinivasan. The gain is for small k.
