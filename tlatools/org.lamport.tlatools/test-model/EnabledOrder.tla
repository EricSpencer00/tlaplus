---- MODULE EnabledOrder ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Step == y' = x' + 1 /\ x' = (x + 1) % 3
Init == x = 0 /\ y = 1
Spec == Init /\ [][x' = (x + 1) % 3 /\ y' = x' + 1]_vars /\ WF_vars(Step)
Choose == x = 0 /\ y = 0 /\ [][x' \in {0, 1} /\ UNCHANGED y]_vars /\ WF_vars(x' # x /\ x' \in {0, 1} /\ UNCHANGED y)
Swapped == Init /\ [][x' = (x + 1) % 3 /\ y' = x' + 1]_vars /\ WF_vars((x + 1) % 3 = x' /\ x' + 1 = y')
Prog == []<>(x = 2)
Live == \EE h : [](h \in 0..2) /\ [](h = x) /\ [][h' = x']_<<x, h>> /\ WF_h(h' = x')
====
