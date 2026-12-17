⍝ The sine-grid signs of Delta(3,6) in one line. Dyalog APL, default settings.
⍝ check_grid.py does the same with exact counts and interval bounds.

×(⍪-((1○t)÷1○(○÷3)+t←○(⍳3)÷6)*3)⊥1 14 36 14 1
⍝ ¯1 1 ¯1

⍝ Read from the right:
⍝   1 14 36 14 1    the coefficients of H
⍝   ⊥               as digits in the bases on its left, which is Horner's rule
⍝   t←○(⍳3)÷6       the angles pi j÷n for j = 1 2 3
⍝   (○÷3)+t         the same plus pi÷k
⍝   1○              sine. The ratio of the two, cubed, is the grid 0.125 1 8
⍝   ⍪-              minus the grid, as a column: one base in each row
⍝   ×               the signs of the values ¯879÷4096, 10 and ¯879

⍝ For rank k on the left and n on the right, 2 ≤ k ≤ n÷2, starting from the lattice counts:

signs←{h←{⍵-¯1↓0,⍵}⍣⍵⊢((¯1*¯1+⍳⍺)×(¯1+⍳⍺)!⍵)+.×(⍵-1)!(⍵-⍺+1)+(⌽⍳⍺)∘.×⍳⍵ ⋄ t←○(⍳¯1+⍵-⌈⍵÷⍺)÷⍵ ⋄ ×(⍪-((1○t)÷1○t+○÷⍺)*⍺)⊥⌽h}

3 signs 6
⍝ ¯1 1 ¯1

2 signs 4
⍝ 0

⍝   (⌽⍳⍺)∘.×⍳⍵      the products (k-i)(d+1), i = 0 to k-1 down, d = 0 to n-1 across
⍝   (⍵-1)!(⍵-⍺+1)+  binomials: points with i chosen coordinates above the bound d
⍝   +.×             inclusion-exclusion over i. For (3,6): 1 20 141 580 1751 4332
⍝   {⍵-¯1↓0,⍵}⍣⍵    n differences, which multiply by (1-z)*n: 1 14 36 14 1 0

⍝ Every rank from 2 to n÷2 for n = 4 to 13, 30 pairs. Keep those whose signs do not alternate.

⊃,/{n←⍵ ⋄ k←1+⍳¯1+⌊n÷2 ⋄ (k,¨n)/⍨~{(⍵ signs n)≡¯1*⍳¯1+n-⌈n÷⍵}¨k}¨3+⍳10
⍝ 2 4

⍝ From n = 14 some binomials pass 2*53, and rounding can reach the signs. check_grid.py goes on.
