---- MODULE RealsAssume ----
EXTENDS Reals, FiniteSets
ASSUME 0.1 + 0.2 = 0.3
ASSUME 1/3 + 1/3 + 1/3 = 1
ASSUME 1/2 < 2/3 /\ 3/2 > 1 /\ 1/2 <= 0.5 /\ 0.5 >= 1/2 /\ ~(1/2 > 1/2)
ASSUME 0.5 = 1/2 /\ 2.0 = 2 /\ 2.0 \in Int /\ 4/2 \in Nat
ASSUME -(1/2) = -0.5 /\ (1/2)^2 = 1/4 /\ (2/3)^(-1) = 3/2 /\ 1.5 * 2 = 3
ASSUME 1/2 \in Real /\ 3 \in Real /\ 1/2 \notin Int /\ -1/2 \notin Nat
ASSUME {1/2, 1, 0.5} = {1, 1/2} /\ Cardinality({0.25, 1/4, 2/8}) = 1
ASSUME 7 \div 2 = 3 /\ 7 % 2 = 1 /\ 2 + 3 = 5
ASSUME 2147483647 + 0.5 > 2147483647
ASSUME 0.30 - 0.1 = 0.2 /\ 1 - 0.75 = 1/4 /\ 10 / 4 = 2.5
ASSUME [r \in {1/2, 1/3} |-> r * 2] = [r \in {1/3, 1/2} |-> 2 * r]
ASSUME (CHOOSE r \in {1/3, 0.2, 1/2} : \A s \in {1/3, 0.2, 1/2} : r <= s) = 1/5
====
