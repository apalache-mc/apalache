---- MODULE InstanceWithScope ----
\* The module InstanceWithScopeU also defines G. The operators in `INSTANCE ... WITH ...`
\* must be looked up in the module that contains this INSTANCE.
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
