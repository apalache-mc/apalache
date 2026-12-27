---- MODULE ParamInstanceAux ----
EXTENDS Integers
CONSTANT K
VARIABLES x, y

vars == <<x, y>>
Start == x = 1 /\ y = "a"
Add(i) == x' = x + i /\ y' = "b"

Init == Start
Next == Add(K) \/ UNCHANGED vars
====
