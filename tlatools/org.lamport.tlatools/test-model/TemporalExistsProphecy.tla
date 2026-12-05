---- MODULE TemporalExistsProphecy ----
EXTENDS Naturals
VARIABLE out
Init == out = 0
Decide == out = 0 /\ out' \in {1, 2}
Bad == out = 0 /\ out' \in {1, 2, 3}
Spec == Init /\ [][Decide]_out
BadSpec == Init /\ [][Bad]_out
\* h guesses the decision in advance: TLC needs a prophecy variable to verify
\* this by refinement mapping.
Guess(h) == h \in {1, 2} /\ out = 0 /\ [][out = 0 /\ out' = h /\ h' = h]_<<out, h>>
Prop == \EE h : Guess(h)
====
