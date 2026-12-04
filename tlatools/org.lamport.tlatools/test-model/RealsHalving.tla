---- MODULE RealsHalving ----
EXTENDS Reals
VARIABLES x, t
Init == x = 1 /\ t = 0
Halve == x > 1/64 /\ x' = x / 2 /\ t' = t + 0.5
Reset == x <= 1/64 /\ x' = 1 /\ t' = 0
Next == Halve \/ Reset
Spec == Init /\ [][Next]_<<x, t>> /\ WF_<<x,t>>(Next)
Pos == x > 0 /\ x \in Real /\ t \in Real
TimeBound == t <= 3
TooSmall == x >= 1/32
GetsSmall == <>(x < 0.02)
====
