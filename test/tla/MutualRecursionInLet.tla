---------------------- MODULE MutualRecursionInLet ----------------------
EXTENDS Integers

IsEven(n) ==
    LET RECURSIVE Even(_), Odd(_)
        Even(i) == IF i = 0 THEN TRUE ELSE Odd(i - 1)
        Odd(i) == IF i = 0 THEN FALSE ELSE Even(i - 1)
    IN Even(n)
=========================================================================
