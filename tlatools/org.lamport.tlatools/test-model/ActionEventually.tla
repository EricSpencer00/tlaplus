---- MODULE ActionEventually ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 4
Fair == Init /\ [][Next]_x /\ WF_x(Next)
Unfair == Init /\ [][Next]_x

WrapsAround == <><<x' = 0>>_x
StepFrom2 == [](x = 2 => <><<x = 3 /\ x' = 0>>_x)
Chain == <>(x = 2 /\ <><<x' = 0 /\ x = 3>>_x)
Mixed == <>[](x = 3) \/ <><<x' = 1>>_x
AfterTwoNever5 == [](x = 2 => [][x' # 5]_x)
AfterTwoNeverReset == [](x = 2 => [][x' # 0]_x)
Never5 == <><<x' = 5>>_x
====
