---- MODULE HiddenSpec ----
EXTENDS Naturals
VARIABLE hr
Tick(m) == m' = (m + 1) % 3 /\ hr' = IF m = 2 THEN (hr + 1) % 4 ELSE hr
Inner(m) == hr = 0 /\ m = 0 /\ [][Tick(m)]_<<hr, m>> /\ WF_<<hr, m>>(Tick(m))
Spec == \EE m : Inner(m)
Unfair == \EE m : hr = 0 /\ m \in 0..2 /\ [][Tick(m)]_<<hr, m>>
TypeOK == hr \in 0..3
Prog == []<>(hr = 3)
Bad == [](hr < 3)
====
