---- MODULE InstanceWithScopeU ----
EXTENDS Integers
CONSTANT
  \* @type: Int;
  F
G == 1
I == INSTANCE InstanceWithScopeT WITH P <- 10 * F + G
INSTANCE InstanceWithScopeT WITH P <- 10 * F + G
LOCAL K == INSTANCE InstanceWithScopeT WITH P <- 10 * F + G
InLocal == K!Test
InLet == LET Z == INSTANCE InstanceWithScopeT WITH P <- 10 * F + G IN Z!Test
====
