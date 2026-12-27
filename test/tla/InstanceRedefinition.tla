---- MODULE InstanceRedefinition ----
\* This module and InstanceRedefinitionAux both define vars and AddOne. SANY issues a warning
\* and lets every module use its own definition.
EXTENDS Integers
VARIABLES
  \* @type: Int;
  x,
  \* @type: Int;
  y

\* The type annotation also applies to vars in InstanceRedefinitionAux.
\* @type: <<Int, Int>>;
vars == <<x, y>>

AddOne(i) == i + 100

INSTANCE InstanceRedefinitionAux

Inv ==
  /\ x = 1
  /\ AddOne(x) = 101
====
