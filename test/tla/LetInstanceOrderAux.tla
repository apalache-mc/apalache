------------------------ MODULE LetInstanceOrderAux ------------------------
EXTENDS Integers

CONSTANT
    \* @type: Int;
    N

Zeta == N
Alpha == Zeta + 1
Mike(i) == Alpha + i
Bravo == Mike(1)
Yankee == Bravo + Alpha
Charlie == Yankee + Zeta
Xray == Charlie + Mike(2)
Delta == Xray + Bravo
============================================================================
