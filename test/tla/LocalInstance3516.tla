----------- MODULE LocalInstance3516 -------------
(* Regression test for issue #3516: a LOCAL instance must not capture operators
   from the calling module. *)
------------------ MODULE CntSmall -----------------------
VARIABLE
  \* @type: Int;
  u
Up == u' = u
Twice == Up /\ u = 1
==========================================================
VARIABLE
  \* @type: Int;
  x
LOCAL J == INSTANCE CntSmall WITH u <- x
Up == x' = 7
Init == x = 1
Next == J!Twice
Inv == x /= 7
==========================================================
