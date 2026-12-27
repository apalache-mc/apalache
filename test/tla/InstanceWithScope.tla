---- MODULE InstanceWithScope ----
\* The module InstanceWithScopeU also defines G. Names in this `INSTANCE ... WITH ...`
\* must be resolved in the module that contains it.
EXTENDS Integers
VARIABLE
  \* @type: Int;
  x
G == 2
J == INSTANCE InstanceWithScopeU WITH F <- G
Init == x = 0
Next == UNCHANGED x
Inv ==
  /\ J!I!Test = 21
  /\ J!Test = 21
  /\ J!InLocal = 21
  /\ J!InLet = 21
====
