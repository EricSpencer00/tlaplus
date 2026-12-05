---- MODULE WhilePlus ----
EXTENDS Naturals
VARIABLES x, y, broken
vars == <<x, y, broken>>
Init == x = 0 /\ y = 0 /\ broken = FALSE
Env == ~broken /\ x' = (x + 1) % 3 /\ UNCHANGED <<y, broken>>
Comp == y' = x /\ UNCHANGED <<x, broken>>
CompBad == ~broken /\ x = 1 /\ y' = 2 /\ UNCHANGED <<x, broken>>
EnvBad == ~broken /\ x' = 5 /\ broken' = TRUE /\ UNCHANGED y
CompAfter == broken /\ y' = 7 /\ UNCHANGED <<x, broken>>
EnvBoth == ~broken /\ x' = 5 /\ y' = 9 /\ broken' = TRUE

Good    == Init /\ [][Env \/ Comp]_vars
BadComp == Init /\ [][Env \/ Comp \/ CompBad]_vars
EnvFirst == Init /\ [][Env \/ Comp \/ EnvBad \/ CompAfter]_vars
SameStep == Init /\ [][Env \/ Comp \/ EnvBoth]_vars
GoodFair == Good /\ WF_vars(Comp) /\ WF_vars(Env)

E == x = 0 /\ [][x' = (x + 1) % 3 /\ y' = y]_x
M == y = 0 /\ [][y' = x /\ x' = x]_y
MLive == M /\ WF_y(y' = x /\ x' = x)

WhilePlus == E -+-> M
Implies == E => M
WhilePlusLive == E -+-> MLive
====
