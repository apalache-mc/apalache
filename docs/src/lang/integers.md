# Integers

[[Back to all operators]](./standard-operators.md)

The integer literals belong to the core language. They are written by
using the standard syntax: 0, 1, -1, 2, -2, 3, -3, ... Importantly, TLA+
integers are unbounded. They do not have any fixed bit width, and they cannot
overflow. In Apalache, these literals have the type `Int`.

The integer operators are defined in the standard module `Integers`. To use
it, write the `EXTENDS` clause in the first lines of your module. Like this:

```tla
---- MODULE MyArithmetics ----
EXTENDS Integers
...
==============================
```

## Integers in Apalache and SMT

Although you can write arbitrary expressions over integers in TLA+, Apalache
translates these expressions as constraints in
[SMT](https://en.wikipedia.org/wiki/Satisfiability_modulo_theories).
Some expressions are easier to solve than others.
For instance, the expression `2 * x > 5` belongs to linear integer arithmetic,
which can be solved more efficiently than general arithmetic.
For state variables `x` and `y`, the expression `x * y > 5` belongs to
non-linear integer arithmetic, which is harder to solve than linear arithmetic.

When your specification is using only integer literals, e.g., `1`, `2`, `42`,
but none of the operators from the `Integers` module, the integers can
be avoided altogether. For instance, you can replace the integer constants
with string constants, e.g., `"1"`, `"2"`, `"42"`. The string constants are
translated as constants in the SMT constraints. This simple trick may bring
your specification into a much simpler theory. Sometimes, this trick allows z3
to use parallel algorithms.

## <a id="const"></a> Constants

The module `Integers` defines two constant sets (technically, they are
operators without arguments):

 - The set `Int` that consists of all integers. _This set is infinite._
    In Apalache, the set `Int` has the type `Set(Int)`.
    A bit confusing, right? :sunglasses:
 - The set `Nat` that consists of all natural numbers, that is,
   `Nat` contains every integer `x` that has the property `x >= 0`.
   _This set is infinite._
   In Apalache, the set `Nat` has the type... `Set(Int)`.

----------------------------------------------------------------------------

## Operators

### <a id="range"></a> Integer range

**Notation:** `a..b`

**LaTeX notation:** `a..b`

**Arguments:** Two arguments. The result is only defined when both arguments
are evaluated to integer values.

**Apalache type:** `(Int, Int) => Set(Int)`.

**Effect:** `a..b` evaluates to the finite set `{i \in Int: a <= i /\ i <= b}`,
that is, the set of all integers in the range from `a` to `b`, including `a`
and `b`.  If `a > b`, then `a..b` is the empty set `{}`.

**Determinism:** Deterministic.

**Errors:** In pure TLA+, the result is undefined if one of the arguments
evaluates to a non-integer value. In this case, Apalache statically reports a
type error, whereas TLC reports a runtime error.

**Example in TLA+:**

```tla
  0..10    \* { 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10 }
  -5..3    \* { -5, -4, -3, -2, -1, 0, 1, 2, 3 }
  10..0    \* { }
  "a".."z" \* runtime error in TLC, type error in Apalache
  {1}..{3} \* runtime error in TLC, type error in Apalache
```

**Example in Python:** `a..b` can be written as `set(range(a, b + 1))` in
python.

```python
>>> set(range(0, 10 + 1))
{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10}
>>> set(range(10, 2))
set()

```

----------------------------------------------------------------------------

### <a id="uminus"></a> Unary integer negation

**Notation:** `-i`

**LaTeX notation:** `-i`

**Arguments:** One argument. The result is only defined when the argument
evaluates to an integer.

**Apalache type:** `Int => Int`.

**Effect:** `-i` evaluates to the negation of `i`.

**Determinism:** Deterministic.

**Errors:** In pure TLA+, the result is undefined if the argument
evaluates to a non-integer value. In this case, Apalache statically reports a
type error, whereas TLC reports a runtime error.

**Example in TLA+:**

```tla
  -(5)    \* -5, note that '-5' is just a literal, not operator application
  -(-5)   \* 5
  -x      \* negated value of x
```

**Example in Python:**

```python
>>> -(5)
-5
>>> -(-5)
5

```

----------------------------------------------------------------------------

### <a id="plus"></a> Integer addition

**Notation:** `a + b`

**LaTeX notation:** `a + b`

**Arguments:** Two arguments. The result is only defined when both arguments
are evaluated to integer values.

**Apalache type:** `(Int, Int) => Int`.

**Effect:** `a + b` evaluates to the sum of `a` and `b`.

**Determinism:** Deterministic.

**Errors:** No overflow is possible. In pure TLA+, the result is undefined if
one of the arguments evaluates to a non-integer value. In this case, Apalache
statically reports a type error, whereas TLC reports a runtime error.

**Example in TLA+:**

```tla
  5 + 3     \* 8
  (-5) + 3  \* -2
```

**Example in Python:**

```python
>>> 5 + 3
8
>>> (-5) + 3
-2

```

----------------------------------------------------------------------------

### <a id="minus"></a> Integer subtraction

**Notation:** `a - b`

**LaTeX notation:** `a - b`

**Arguments:** Two arguments. The result is only defined when both arguments
are evaluated to integer values.

**Apalache type:** `(Int, Int) => Int`.

**Effect:** `a - b` evaluates to the difference of `a` and `b`.

**Determinism:** Deterministic.

**Errors:** No overflow is possible. In pure TLA+, the result is undefined if
one of the arguments evaluates to a non-integer value. In this case, Apalache
statically reports a type error, whereas TLC reports a runtime error.

**Example in TLA+:**

```tla
  5 - 3         \* 2
  (-5) - 3      \* -8
  (-5) - (-3)   \* -2
```

**Example in Python:**

```python
>>> 5 - 3
2
>>> (-5) - 3
-8
>>> (-5) - (-3)
-2

```

----------------------------------------------------------------------------

### <a id="mult"></a> Integer multiplication

**Notation:** `a * b`

**LaTeX notation:** `a * b`

**Arguments:** Two arguments. The result is only defined when both arguments
are evaluated to integer values.

**Apalache type:** `(Int, Int) => Int`.

**Effect:** `a * b` evaluates to the product of `a` and `b`.

**Determinism:** Deterministic.

**Errors:** No overflow is possible. In pure TLA+, the result is undefined if
one of the arguments evaluates to a non-integer value. In this case, Apalache
statically reports a type error, whereas TLC reports a runtime error.

**Example in TLA+:**

```tla
  5 * 3     \* 15
  (-5) * 3  \* -15
```

**Example in Python:**

```python
>>> 5 * 3
15
>>> (-5) * 3
-15

```

----------------------------------------------------------------------------

### <a id="div"></a> Integer division

**Notation:** `a \div b`

**LaTeX notation:** ![div](./img/div.png)

**Arguments:** Two arguments. The result is only defined when both arguments
are evaluated to integer values, and the second argument is different from 0.

**Apalache type:** `(Int, Int) => Int`.

**Effect:** Euclidean division, as defined by [Boute
(TOPLAS'92)](https://dl.acm.org/doi/10.1145/128861.128862): For every integer
`a` and nonzero integer `b`, the quotient `q = a \div b` and remainder `r = a % b`
are the unique integers satisfying both

```text
a = b * q + r, and
0 <= r < |b|.
```

Thus, division rounds down (toward negative infinity) when `b > 0`, and rounds
up (toward positive infinity) when `b < 0`.

[Specifying Systems][] and [TLC v1.8.0+][tlc-division-1.8.0] only cover positive divisors, with a compatible definition.
For negative divisors, Apalache's definition follows SMT-LIB.
Note that this is different from truncating division in C, Java, Scala, and Rust, and different from Python's `//` floor division.

| `a` | `b` | Truncation toward zero | Python `a // b` | Apalache `a \div b` | Apalache `a % b` |
|----:|----:|-----------------------:|----------------:|--------------------:|----------------:|
| 100 | 3 | 33 | 33 | 33 | 1 |
| -100 | 3 | -33 | -34 | -34 | 2 |
| 100 | -3 | -33 | -34 | -33 | 1 |
| -100 | -3 | 33 | 33 | 34 | 2 |


**Determinism:** Deterministic.

**Errors:** No overflow is possible. In pure TLA+, the result is undefined if
one of the arguments evaluates to a non-integer value. In this case, Apalache
statically reports a type error, whereas TLC reports a runtime error. The value
of `a \div b` is undefined for `b = 0`.

**Example in TLA+ (Apalache):**

```tla
    100  \div   3   \*  33
  (-100) \div   3   \* -34
    100  \div (-3)  \* -33
  (-100) \div (-3)  \*  34
```

**Example in Python:** For nonzero `b`, this computes the same quotient as Apalache:

```python
r = a % abs(b)
q = (a - r) // b
```

The final `//` floor division is exact, so Python's rounding rule does not affect the result.

----------------------------------------------------------------------------

### <a id="mod"></a> Integer remainder

**Notation:** `a % b`

**LaTeX notation:** `a % b`

**Arguments:** Two arguments. The result is only defined when both arguments
are evaluated to integer values, and the second argument is different from 0.

**Apalache type:** `(Int, Int) => Int`.

**Effect:** `a % b` is the Euclidean remainder described in
[Integer division](#div). It satisfies both:

```text
a = b * (a \div b) + (a % b)
0 <= a % b < |b|
```

The result is always nonnegative, even when either operand is negative.
In contrast, `%` in C, Java, Scala, and Rust gives a nonzero remainder the
sign of the dividend, while Python's `%` gives it the sign of the divisor.
TLC requires a positive divisor for `%`.

**Determinism:** Deterministic.

**Errors:** No overflow is possible. In pure TLA+, the result is undefined if
one of the arguments evaluates to a non-integer value. In this case, Apalache
statically reports a type error, whereas TLC reports a runtime error. The value
of `a % b` is undefined for `b = 0`.

**Example in TLA+ (Apalache):**

```tla
    100  %   3   \* 1
  (-100) %   3   \* 2
    100  % (-3)  \* 1
  (-100) % (-3)  \* 2
```

**Example in Python:** For nonzero `b`, `a % abs(b)` produces the same result as Apalache:

```python
>>> 100 % abs(3)
1
>>> -100 % abs(3)
2
>>> 100 % abs(-3)
1
>>> -100 % abs(-3)
2
```

----------------------------------------------------------------------------

### <a id="pow"></a> Integer exponentiation

**Notation:** `a^b`

**LaTeX notation:** ![exp](./img/exp.png)

**Arguments:** Two arguments. The result is only defined when both arguments
are evaluated to integer values, and these values fall into one of the several
cases:

 1. `b > 0`,
 2. `b = 0` and `a /= 0`.

**Apalache type:** `(Int, Int) => Int`.

**Effect:** `a^b` evaluates to `a` raised to the `b`-th power:

 - If `b = 1`, then `a^b` is defined as `a`.
 - If `a = 0` and `b > 0`, then `a^b` is defined as `0`.
 - If `a /= 0` and `b > 1`, then `a^b` is defined as `a * a^(b-1)`.
 - In all other cases, `a^b` is undefined.

In TLA+, `a^b` extends to reals, see Chapter 18 in [Specifying Systems].
For instance, `3^(-5)` is defined on reals. However, reals are supported
neither by TLC, nor by Apalache.

**Determinism:** Deterministic.

**Errors:** No overflow is possible. In pure TLA+, the result is undefined if
one of the arguments evaluates to a non-integer value. In this case, Apalache
statically reports a type error, whereas TLC reports a runtime error.

**Example in TLA+:**

```tla
  5^3       \* 125
  (-5)^3    \* -125
  0^3       \* 0
  1^5       \* 1
  (-1)^5    \* -1
  0^0       \* undefined on integers, TLC reports a runtime error
  5^(-3)    \* undefined on integers, TLC reports a runtime error
```

**Example in Python:**

```python
>>> 5 ** 3
125
>>> (-5) ** 3
-125
>>> 0 ** 3
0
>>> 1 ** 5
1
>>> (-1) ** 5
-1
>>> 0 ** 0
1
>>> 5 ** (-3)
0.008

```

----------------------------------------------------------------------------

### <a id="lt"></a> Integer less-than

**Notation:** `a < b`

**LaTeX notation:** `a < b`

**Arguments:** Two arguments. The result is only defined when both arguments
are evaluated to integer values.

**Apalache type:** `(Int, Int) => Bool`.

**Effect:** `a < b` evaluates to:

  - `TRUE`, if `a` is less than `b`,
  - `FALSE`, otherwise.

**Determinism:** Deterministic.

**Errors:** In pure TLA+, the result is undefined if
one of the arguments evaluates to a non-integer value. In this case, Apalache
statically reports a type error, whereas TLC reports a runtime error.

**Example in TLA+:**

```tla
  1 < 5     \* TRUE
  5 < 5     \* FALSE
  5 < 1     \* FALSE
```

**Example in Python:**

```python
>>> 1 < 5
True
>>> 5 < 5
False
>>> 5 < 1
False

```

----------------------------------------------------------------------------

### <a id="lte"></a> Integer less-than-or-equal

**Notation:** `a <= b` or `a =< b` or `a \leq b`

**LaTeX notation:**  ![leq](./img/leq.png)

**Arguments:** Two arguments. The result is only defined when both arguments
are evaluated to integer values.

**Apalache type:** `(Int, Int) => Bool`.

**Effect:** `a <= b` evaluates to:

  - `TRUE`, if `a < b` or `a = b`.
  - `FALSE`, otherwise.

**Determinism:** Deterministic.

**Errors:** No overflow is possible. In pure TLA+, the result is undefined if
one of the arguments evaluates to a non-integer value. In this case, Apalache
statically reports a type error, whereas TLC reports a runtime error.

**Example in TLA+:**

```tla
  1 <= 5     \* TRUE
  5 <= 5     \* TRUE
  5 <= 1     \* FALSE
```

**Example in Python:**

```python
>>> 1 <= 5
True
>>> 5 <= 5
True
>>> 5 <= 1
False

```

----------------------------------------------------------------------------

### <a id="gt"></a> Integer greater-than

**Notation:** `a > b`

**LaTeX notation:** `a > b`

**Arguments:** Two arguments. The result is only defined when both arguments
are evaluated to integer values.

**Apalache type:** `(Int, Int) => Bool`.

**Effect:** `a > b` evaluates to:

  - `TRUE`, if `a` is greater than `b`,
  - `FALSE`, otherwise.

**Determinism:** Deterministic.

**Errors:** No overflow is possible. In pure TLA+, the result is undefined if
one of the arguments evaluates to a non-integer value. In this case, Apalache
statically reports a type error, whereas TLC reports a runtime error.

**Example in TLA+:**

```tla
  1 > 5     \* FALSE
  5 < 5     \* FALSE
  5 > 1     \* TRUE
```

**Example in Python:**

```python
>>> 1 > 5
False
>>> 5 > 5
False
>>> 5 > 1
True

```

----------------------------------------------------------------------------

### <a id="gte"></a> Integer greater-than-or-equal

**Notation:** `a >= b` or `a \geq b`

**LaTeX notation:**  ![geq](./img/geq.png)

**Arguments:** Two arguments. The result is only defined when both arguments
are evaluated to integer values.

**Apalache type:** `(Int, Int) => Bool`.

**Effect:** `a >= b` evaluates to:

  - `TRUE`, if `a > b` or `a = b`.
  - `FALSE`, otherwise.

**Determinism:** Deterministic.

**Errors:** No overflow is possible. In pure TLA+, the result is undefined if
one of the arguments evaluates to a non-integer value. In this case, Apalache
statically reports a type error, whereas TLC reports a runtime error.

**Example in TLA+:**

```tla
  1 >= 5     \* FALSE
  5 >= 5     \* TRUE
  5 >= 1     \* TRUE
```

**Example in Python:**

```python
>>> 1 >= 5
False
>>> 5 >= 5
True
>>> 5 >= 1
True

```

----------------------------------------------------------------------------

### <a id="eq"></a> Equality and inequality

The operators `a = b` and `a /= b` are core operators of TLA+, and thus they are
not defined in the module `Integers`, see [Logic](./logic.md).


[Specifying Systems]: http://lamport.azurewebsites.net/tla/book.html?back-link=learning.html
[tlc-division-1.8.0]: https://github.com/tlaplus/tlaplus/blob/v1.8.0/tlatools/org.lamport.tlatools/src/tlc2/module/Integers.java
