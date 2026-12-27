---- MODULE ParamInstance ----
\* The operators of ParamInstanceAux depend on P's parameter, even when they refer to one another.
EXTENDS Integers
VARIABLES
  \* @type: Int;
  x,
  \* @type: Str;
  y

P(k) == INSTANCE ParamInstanceAux WITH K <- k

Init == P(2)!Init
Next == P(2)!Next

\* x = 5 is reachable in two steps, and x = 7 is reachable in three steps
Inv ==
  /\ x <= 5
  /\ x > 1 => y = "b"
====
