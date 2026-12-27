------------------------------ MODULE ExceptAt --------------------------------
\* The meaning of `@` in EXCEPT, see p. 304 of Specifying Systems:
\*  - Several updates are applied one after another, so `@` includes the effect of the earlier updates.
\*  - `@` is an expression, so @' is the value of this expression in the next state.
\* TLC does not support @', see https://github.com/tlaplus/tlaplus/issues/1521.
EXTENDS Integers

VARIABLES
    \* @type: Bool;
    x,
    \* @type: Str -> Bool;
    f

\* @type: Bool => Bool;
Id(a) == a

\* @type: Bool => Bool;
Prime(a) == a'

\* @type: Bool => (Int -> Bool);
Fun(b) == [ i \in 1..2 |-> b ]

Names == { "same index", "maybe same index", "prime", "prime and LET", "prime and operator", "prime after update" }

Init ==
    /\ x = FALSE
    /\ f = [ n \in Names |-> TRUE ]

Next ==
    /\ x' = ~x
    /\ f' = [ n \in Names |->
        CASE n = "same index" ->
                [ Fun(x) EXCEPT ![1] = ~@, ![1] = ~@ ][1] = x
          [] n = "maybe same index" ->
                \A i, j \in 1..2:
                  [ Fun(x) EXCEPT ![i] = ~@, ![j] = ~@ ][j] = (IF i = j THEN x ELSE ~x)
          [] n = "prime" ->
                [ Fun(x) EXCEPT ![1] = @' ][1] = x'
          [] n = "prime and LET" ->
                [ Fun(x) EXCEPT ![1] = LET a == @ IN a' ][1] = x'
          [] n = "prime and operator" ->
                [ Fun(x) EXCEPT ![1] = Prime(@) ] = [ Fun(x) EXCEPT ![1] = Id(@)' ]
          [] n = "prime after update" ->
                [ Fun(x) EXCEPT ![1] = ~@, ![1] = @' ][1] = ~x'
      ]

Inv == \A n \in Names: f[n]
===============================================================================
