---- MODULE ParamInstance ----
\* The operators of ParamInstanceAux depend on the parameter of P, even if they refer to each other.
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
