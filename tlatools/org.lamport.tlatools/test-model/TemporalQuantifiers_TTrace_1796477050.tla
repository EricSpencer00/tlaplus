---- MODULE TemporalQuantifiers_TTrace_1796477050 ----
EXTENDS Sequences, TLCExt, Toolbox, TemporalQuantifiers, Naturals, TLC, TemporalQuantifiers_TEConstants

_expression ==
    LET TemporalQuantifiers_TEExpression == INSTANCE TemporalQuantifiers_TEExpression
    IN TemporalQuantifiers_TEExpression!expression
----

_trace ==
    LET TemporalQuantifiers_TETrace == INSTANCE TemporalQuantifiers_TETrace
    IN TemporalQuantifiers_TETrace!trace
----

_prop ==
    ~(([]<>(
            out = (2)
    ))/\([]<>(
            out = (3)
    )))
----

_init ==
    /\ out = _TETrace[1].out
----

_next ==
    /\ \E i,j \in DOMAIN _TETrace:
        /\ \/ /\ j = i + 1
              /\ i = TLCGet("level")
           \/ /\ i = _TTraceLassoEnd
              /\ j = _TTraceLassoStart
        /\ out  = _TETrace[i].out
        /\ out' = _TETrace[j].out

\* Uncomment the ASSUME below to write the states of the error trace
\* to the given file in Json format. Note that you can pass any tuple
\* to `JsonSerialize`. For example, a sub-sequence of _TETrace.
    \* ASSUME
    \*     LET J == INSTANCE Json
    \*         IN J!JsonSerialize("TemporalQuantifiers_TTrace_1796477050.json", _TETrace)


_view ==
    <<out, IF TLCGet("level") = _TTraceLassoEnd + 1 THEN _TTraceLassoStart ELSE TLCGet("level")>>
=============================================================================

 Note that you can extract this module `TemporalQuantifiers_TEExpression`
  to a dedicated file to reuse `expression` (the module in the 
  dedicated `TemporalQuantifiers_TEExpression.tla` file takes precedence 
  over the module `TemporalQuantifiers_TEExpression` below).

---- MODULE TemporalQuantifiers_TEExpression ----
EXTENDS Sequences, TLCExt, Toolbox, TemporalQuantifiers, Naturals, TLC, TemporalQuantifiers_TEConstants

expression == 
    [
        \* To hide variables of the `TemporalQuantifiers` spec from the error trace,
        \* remove the variables below.  The trace will be written in the order
        \* of the fields of this record.
        out |-> out
        
        \* Put additional constant-, state-, and action-level expressions here:
        \* ,_stateNumber |-> _TEPosition
        \* ,_outUnchanged |-> out = out'
        
        \* Format the `out` variable as Json value.
        \* ,_outJson |->
        \*     LET J == INSTANCE Json
        \*     IN J!ToJson(out)
        
        \* Lastly, you may build expressions over arbitrary sets of states by
        \* leveraging the _TETrace operator.  For example, this is how to
        \* count the number of times a spec variable changed up to the current
        \* state in the trace.
        \* ,_outModCount |->
        \*     LET F[s \in DOMAIN _TETrace] ==
        \*         IF s = 1 THEN 0
        \*         ELSE IF _TETrace[s].out # _TETrace[s-1].out
        \*             THEN 1 + F[s-1] ELSE F[s-1]
        \*     IN F[_TEPosition - 1]
    ]

=============================================================================



Parsing and semantic processing can take forever if the trace below is long.
 In this case, it is advised to uncomment the module below to deserialize the
 trace from a generated binary file.

\*
\*---- MODULE TemporalQuantifiers_TETrace ----
\*EXTENDS IOUtils, TemporalQuantifiers, TLC, TemporalQuantifiers_TEConstants
\*
\*trace == IODeserialize("TemporalQuantifiers_TTrace_1796477050.bin", TRUE)
\*
\*=============================================================================
\*

---- MODULE TemporalQuantifiers_TETrace ----
EXTENDS TemporalQuantifiers, TLC, TemporalQuantifiers_TEConstants

trace == 
    <<
    ([out |-> 0]),
    ([out |-> 1]),
    ([out |-> 2]),
    ([out |-> 3]),
    ([out |-> 0]),
    ([out |-> 1]),
    ([out |-> 2])
    >>
----


=============================================================================

---- MODULE TemporalQuantifiers_TEConstants ----
EXTENDS TemporalQuantifiers

CONSTANTS _TTraceLassoStart, _TTraceLassoEnd

=============================================================================

---- CONFIG TemporalQuantifiers_TTrace_1796477050 ----
CONSTANTS
_TTraceLassoStart = 4
_TTraceLassoEnd = 7

PROPERTY
    _prop

CHECK_DEADLOCK
    \* CHECK_DEADLOCK off because of PROPERTY or INVARIANT above.
    FALSE

INIT
    _init

NEXT
    _next

VIEW
    _view

CONSTANT
    _TETrace <- _trace

ALIAS
    _expression
=============================================================================
\* Generated on Sat Dec 05 07:24:10 CST 2026