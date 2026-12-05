---- MODULE TemporalExists ----
EXTENDS Naturals
VARIABLE out
Spec == out = 0 /\ [][out' = (out + 1) % 4]_out
TypeOK == out \in 0..3
\* h must tick from 0 to 1 in a step that leaves out unchanged; Spec has no such
\* step, so the witness relies on \EE ignoring stuttering.
Tick(h) == h \in 0..1 /\ h = 0 /\ out = 0 /\
  [][\/ h = 0 /\ h' = 1 /\ out' = out
     \/ h = 1 /\ h' = 0 /\ out' = (out + 1) % 4]_<<out, h>>
Stutter == \EE h : Tick(h)
\* Two hidden variables whose sum tracks out's parity.
Parity(a, b) == a \in 0..1 /\ b \in 0..1 /\ a = 0 /\ b = 0 /\
  [][(a + b) % 2 # (a' + b') % 2 /\ out' # out]_<<out, a, b>>
Two == \EE a, b : Parity(a, b)
Mirror == \EE h : h \in 0..3 /\ [](h = out) /\ [][h' = out']_<<out, h>>
AntiMirror == \EE h : h \in 0..3 /\ [](h # out) /\ [][h' = out']_<<out, h>>
NoDomain == \EE h : h = out /\ [][h' = out']_<<out, h>>
Live == \EE h : h \in 0..3 /\ h = out /\ [][h' = out']_<<out, h>> /\ WF_h(h' = out')
\* As Tick, but h may only change together with out: no stuttering step helps.
Strict == \EE h : h \in 0..1 /\ h = 1 /\ out = 0 /\
  [][h = 1 /\ h' = 0 /\ out' = (out + 1) % 4]_<<out, h>>
====
