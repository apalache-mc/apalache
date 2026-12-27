Fix the handling of `@` in `EXCEPT` for multiple updates to the same index, e.g., `[f EXCEPT ![1] = @ + 1, ![1] = @ + 1]`: `@` now includes the effects of earlier updates
