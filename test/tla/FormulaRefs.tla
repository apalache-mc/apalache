------------------------------ MODULE FormulaRefs -----------------------------
\* A test for the names of subexpressions, e.g., A!2.
EXTENDS Integers

VARIABLES
    \* @type: Int;
    x

A ==
    /\ x > 3
    /\ x > 2

B(y) ==
    /\ y > 3
    /\ y > 2

I(N) == INSTANCE FormulaRefsAux

J == INSTANCE FormulaRefsAux WITH N <- x + 3

Init ==
    x = 2

Next ==
    x' = x

Inv ==
    /\ ~A!1
    /\ ~A!2
    /\ A!1!<< = 2
    /\ B(3)!2
    /\ ~B(x)!2
    /\ J!Pair!1 = 6
    /\ J!Pair!2 = "seven"
    /\ J!Add(1)!1 = 6
    /\ J!Shift(1)!1 = 4
    /\ I(4)!Pair!1 = 5
    /\ I(4)!Add(1)!1 = 5

===============================================================================
