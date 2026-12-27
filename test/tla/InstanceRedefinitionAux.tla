---- MODULE InstanceRedefinitionAux ----
EXTENDS Integers
VARIABLES x, y

vars == <<x, y>>
\* @type: <<Int, Int>>;
LOCAL group == <<y, x>>
AddOne(i) == i + 1

ASSUME AddOneIsGreater == AddOne(0) > 0

Init ==
  /\ x = AddOne(0)
  /\ y = 0
  /\ AddOneIsGreater

Next == UNCHANGED vars \/ UNCHANGED group
====
