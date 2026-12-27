------------------------- MODULE LetInstanceOrder -------------------------
\* The operators of an instance in LET-IN must be defined before they are used.
\* SANY gives us these operators in the order of a hash table.
EXTENDS Integers

VARIABLE
    \* @type: Int;
    x

Sum(k) == LET S == INSTANCE LetInstanceOrderAux WITH N <- k IN S!Delta

Init == x = 0
Next == UNCHANGED x
Inv == Sum(2) = 18 /\ Sum(3) = 23
===========================================================================
