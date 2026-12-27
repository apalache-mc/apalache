------------------------------ MODULE PrimedLet -------------------------------
\* If `a` is defined in LET-IN, a' is the value of its definition in the next state.
EXTENDS Integers

VARIABLES
    \* @type: Int;
    x,
    \* @type: Str -> Bool;
    f

Names == { "both states", "only the next state", "two definitions", "nested", "bound variable", "UNCHANGED" }

Init ==
    /\ x = 0
    /\ f = [ n \in Names |-> TRUE ]

Next ==
    /\ x' = 1 - x
    /\ f' = [ n \in Names |->
        CASE n = "both states" ->
                LET a == x IN a' = 1 - a
          [] n = "only the next state" ->
                LET a == x IN a' = 1 - x
          [] n = "two definitions" ->
                LET a == x b == a + 5 IN b' + a = 6
          [] n = "nested" ->
                LET a == x IN LET b == (LET c == a IN c' + c) IN b = 1
          [] n = "bound variable" ->
                LET a == x IN \A i \in { j \in 0..3: j = a' }: i = 1 - x
          [] n = "UNCHANGED" ->
                LET a == x IN ~(UNCHANGED a)
      ]

Inv == \A n \in Names: f[n]
===============================================================================
