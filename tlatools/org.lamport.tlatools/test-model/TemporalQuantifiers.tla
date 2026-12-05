---- MODULE TemporalQuantifiers ----
EXTENDS Naturals
VARIABLE out
Next == out' = (out + 1) % 4
Fair == out = 0 /\ [][Next]_out /\ WF_out(Next)
Unfair == out = 0 /\ [][Next]_out
Choose == out = 0 /\ [][out' \in {0, 1}]_out /\ WF_out(out' \in {0, 1} /\ out' # out)
Stuck == out = 0 /\ [][out' = 0]_out /\ WF_out(out' = 0)

\* \EE with liveness
Mirror == \EE h : h \in 0..3 /\ h = out /\ [][h' = out']_<<out, h>>
                  /\ WF_<<out, h>>(h' = (h + 1) % 4 /\ out' = h')
InfOne == \EE h : h \in 0..1 /\ [][h' \in 0..1]_h /\ [](h = 1 => out = 1) /\ []<>(h = 1)
Settle == \EE h : h \in 0..1 /\ h = 0 /\ [][h = 0 /\ h' = 1]_h /\ <>[](h = 1)
Toggle == \EE h : h \in 0..1 /\ h = 0 /\ [][h' = 1 - h]_h /\ SF_h(h' = 1 - h /\ out = 1)
\* nested \EE and inferred domains
Nested == \EE h : h \in 0..3 /\ h = out /\ \EE g : g \in 0..3 /\ g = h /\ [][h' = out' /\ g' = h']_<<out, h, g>>
Inferred == \EE h : h = out /\ [][h' = out']_<<out, h>>
Runaway == \EE h : h = 0 /\ [][h' = h + 1]_<<out, h>>
\* \AA
AllMirror == \AA h : (h \in 0..3 /\ h = out /\ [][h' = out']_<<out, h>>) => [](h = out)
AllAny == \AA h : (h \in 0..3) => h = out
AllToggle == \AA h : (h \in 0..1 /\ [][h' = 1 - h]_h) => []<>(h = 1)
AllToggleFair == \AA h : (h \in 0..1 /\ [][h' = 1 - h]_h /\ WF_h(h' = 1 - h)) => []<>(h = 1)
AllSpecFair == \AA h : (h \in {0} /\ [][UNCHANGED h]_h) => []<>(out = 1)
\* h guesses the value out settles on: a prophecy that only liveness decides.
Settles == out = 0 /\ [][out = 0 /\ out' = 1]_out
Flips == out = 0 /\ [][out' = 1 - out]_out /\ WF_out(out' = 1 - out)
Final == \EE h : h \in 0..1 /\ [][UNCHANGED h]_h /\ <>[](out = h)
Alternating == \EE h : h \in 0..1 /\ \AA g : (g \in 0..1) => g = h
====
