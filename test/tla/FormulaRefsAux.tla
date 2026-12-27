---- MODULE FormulaRefsAux ----
\* This module is instantiated in FormulaRefs.
EXTENDS Integers
CONSTANT
    \* @type: Int;
    N
C == "seven"
Pair == <<N + 1, C>>
Add(i) == <<i + N, C>>
====
