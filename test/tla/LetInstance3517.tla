---- MODULE LetInstance3517 ----
VARIABLE
  \* @type: Int;
  x
Small == x = 100
Large == LET Z == INSTANCE CntLet3517 WITH u <- x, Max <- 1 IN Z!Big
Init == x = 1
Next == UNCHANGED x
Inv == ~Large
====
