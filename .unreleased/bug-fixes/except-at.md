Fix `@` in `EXCEPT` with several updates of the same index, e.g., `[f EXCEPT ![1] = @ + 1, ![1] = @ + 1]`: `@` includes the effect of the earlier updates now
