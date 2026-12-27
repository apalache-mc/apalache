------------------------------- MODULE Bug593 -------------------------------
\* Module used in https://github.com/apalache-mc/apalache/issues/593
\*
\* This specification is well-formed, and it always was. The variable `record`
\* below and the LET definition `record` in Bug593Aux are in different scopes.

EXTENDS Integers, Bug593Aux

VARIABLE 
\* @type: { type: Str };
record

Init == record = [ type |-> "B" ]

Next ==
    LET result == Dummy IN
    UNCHANGED record

\* Dummy refers to its local definition, not to the variable
Inv == Dummy = "T"
===============================================================================
