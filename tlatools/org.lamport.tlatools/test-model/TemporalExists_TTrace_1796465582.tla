---- MODULE TemporalExists_TTrace_1796465582 ----
EXTENDS Sequences, TLCExt, TemporalExists, Toolbox, Naturals, TLC

_expression ==
    LET TemporalExists_TEExpression == INSTANCE TemporalExists_TEExpression
    IN TemporalExists_TEExpression!expression
----

_trace ==
    LET TemporalExists_TETrace == INSTANCE TemporalExists_TETrace
    IN TemporalExists_TETrace!trace
----

_inv ==
    ~(
        TLCGet("level") = Len(_TETrace)
        /\
        out = (2)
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
    \*         IN J!JsonSerialize("TemporalExists_TTrace_1796465582.json", _TETrace)

=============================================================================

 Note that you can extract this module `TemporalExists_TEExpression`
  to a dedicated file to reuse `expression` (the module in the 
  dedicated `TemporalExists_TEExpression.tla` file takes precedence 
  over the module `TemporalExists_TEExpression` below).

---- MODULE TemporalExists_TEExpression ----
EXTENDS Sequences, TLCExt, TemporalExists, Toolbox, Naturals, TLC

expression == 
    [
        \* To hide variables of the `TemporalExists` spec from the error trace,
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
\*---- MODULE TemporalExists_TETrace ----
\*EXTENDS IOUtils, TemporalExists, TLC
\*
\*trace == IODeserialize("TemporalExists_TTrace_1796465582.bin", TRUE)
\*
\*=============================================================================
\*

---- MODULE TemporalExists_TETrace ----
EXTENDS TemporalExists, TLC

trace == 
    <<
    ([out |-> 0]),
    ([out |-> 1]),
    ([out |-> 2])
    >>
----


=============================================================================

---- CONFIG TemporalExists_TTrace_1796465582 ----

INVARIANT
    _inv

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
\* Generated on Sat Dec 05 04:13:03 CST 2026