---- MODULE TemporalExistsProphecy_TTrace_1796475932 ----
EXTENDS Sequences, TLCExt, Toolbox, TemporalExistsProphecy, Naturals, TLC

_expression ==
    LET TemporalExistsProphecy_TEExpression == INSTANCE TemporalExistsProphecy_TEExpression
    IN TemporalExistsProphecy_TEExpression!expression
----

_trace ==
    LET TemporalExistsProphecy_TETrace == INSTANCE TemporalExistsProphecy_TETrace
    IN TemporalExistsProphecy_TETrace!trace
----

_prop ==
    ~<>[](
        out = (3)
    )
----

_init ==
    /\ out = _TETrace[1].out
----

_next ==
    /\ \E i,j \in DOMAIN _TETrace:
        /\ \/ /\ j = i + 1
              /\ i = TLCGet("level")
        /\ out  = _TETrace[i].out
        /\ out' = _TETrace[j].out

\* Uncomment the ASSUME below to write the states of the error trace
\* to the given file in Json format. Note that you can pass any tuple
\* to `JsonSerialize`. For example, a sub-sequence of _TETrace.
    \* ASSUME
    \*     LET J == INSTANCE Json
    \*         IN J!JsonSerialize("TemporalExistsProphecy_TTrace_1796475932.json", _TETrace)

=============================================================================

 Note that you can extract this module `TemporalExistsProphecy_TEExpression`
  to a dedicated file to reuse `expression` (the module in the 
  dedicated `TemporalExistsProphecy_TEExpression.tla` file takes precedence 
  over the module `TemporalExistsProphecy_TEExpression` below).

---- MODULE TemporalExistsProphecy_TEExpression ----
EXTENDS Sequences, TLCExt, Toolbox, TemporalExistsProphecy, Naturals, TLC

expression == 
    [
        \* To hide variables of the `TemporalExistsProphecy` spec from the error trace,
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
\*---- MODULE TemporalExistsProphecy_TETrace ----
\*EXTENDS IOUtils, TemporalExistsProphecy, TLC
\*
\*trace == IODeserialize("TemporalExistsProphecy_TTrace_1796475932.bin", TRUE)
\*
\*=============================================================================
\*

---- MODULE TemporalExistsProphecy_TETrace ----
EXTENDS TemporalExistsProphecy, TLC

trace == 
    <<
    ([out |-> 0]),
    ([out |-> 3])
    >>
----


=============================================================================

---- CONFIG TemporalExistsProphecy_TTrace_1796475932 ----

PROPERTY
    _prop

CHECK_DEADLOCK
    \* CHECK_DEADLOCK off because of PROPERTY or INVARIANT above.
    FALSE

INIT
    _init

NEXT
    _next

CONSTANT
    _TETrace <- _trace

ALIAS
    _expression
=============================================================================
\* Generated on Sat Dec 05 07:05:32 CST 2026