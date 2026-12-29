---- MODULE CheckDiv ----
EXTENDS Integers

VARIABLE
    \* @type: Int;
    x

Init == x = -1
Next == UNCHANGED x

Inv == (-1) \div 2 = x \div 2
InvMod == (-1) % 2 = x % 2

\* A negative control: truncation toward zero would incorrectly satisfy this.
InvWrong == x \div 2 = 0
====
