# Setting up specification parameters

Similar to TLC, Apalache requires the specification parameters to be restricted
to finite values. In contrast to TLC, there is a way to initialize parameters
by writing a symbolic constraint, see [Section 5.3](#ConstInit).

## Using INSTANCE

You can set the specification parameters, using the standard `INSTANCE`
expression of TLA+. For instance, below is the example
[`y2k_instance.tla`](https://github.com/apalache-mc/apalache/blob/main/test/tla/y2k_instance.tla),
which instantiates `y2k.tla`:

```tla
{{#include ../../../test/tla/y2k_instance.tla::15}}
```

The downside of this approach is that you have to declare the variables of the
extended specification. This is easy with only two variables, but can quickly
become unwieldy.

## Convention over configuration

Alternatively, you can extend the base module and use overrides:

```tla
{{#include ../../../test/tla/y2k_override.tla::11}}
```

## <a id="ConstInit"></a> ConstInit predicate

This approach is similar to the ``Init`` operator, but applied to the
constants. We define a special operator, e.g., called ``ConstInit``. For
instance, below is the example
[`y2k_cinit.tla`](https://github.com/apalache-mc/apalache/blob/main/test/tla/y2k_cinit.tla):

```tla
{{#include ../../../test/tla/y2k_cinit.tla::13}}
```

To use `ConstInit`, pass it as the argument to `apalache-mc`. For instance, for
`y2k_cinit`, we would run the model checker as follows:

```tla
$ cd $APALACHE_HOME/test/tla
$ apalache-mc check --inv=Safety \
  --length=20 --cinit=ConstInit y2k_cinit.tla
```

### Parameterized initialization

As a bonus of this approach, Apalache allows one to check a specification over a
bounded set of parameters. For example:

```tla
CONSTANT N, Values

ConstInit ==
  /\ N \in 3..10
  /\ Values \in SUBSET 0..4
  /\ Values /= {}
```

The model checker will try the instances for all the combinations of
the parameters specified in ``ConstInit``, that is, in our example, it will
consider ``N \in 3..10`` and all non-empty value sets that are subsets of ``0..4``.

### Limitation

`ConstInit` should be a conjunction of assignments and optional additional
constraints on the constants. Use `N \in {10, 20}` rather than
`N = 10 \/ N = 20` to give `N` multiple possible values.

Apalache can substitute a literal for a constant when `ConstInit` directly
requires an equality such as `N = 10`, including through operator calls such as
`LET FixN == N = 10 IN FixN`. Operator calls are expanded before extracting
these bindings; merely defining an operator does not assert its body.
An equality used as a test is not a binding. For example, in
`N \in {10, 20} /\ F = (IF N = 10 THEN 0 ELSE 1)`, the test `N = 10`
determines `F` but does not restrict `N` to `10`.

## TLC configuration file

We support configuring Apalache via TLC configuration files; these files are
produced automatically by TLA Toolbox, for example. TLC configuration files
allow one to specify which initialization predicate and transition predicate to
employ, which invariants to check, as well as to initialize specification
parameters. Some features of the TLC configuration files are not supported yet.
Check the manual page on ["Syntax of TLC Configuration Files"](./tlc-config.md).

**Behavior in versions >=0.25.0:**

Apalache never loads a TLC configuration file, unless a filename is passed
via the option `--config=<filename>`. If a filename is passed but the file
does not exist, Apalache reports an error.

**Behavior in versions <0.25.0:**

If you are checking a file `<myspec>.tla`, and the file `<myspec>.cfg` exists in
the same directory, it will be picked up by Apalache automatically. You can also
explicitly specify which configuration file to use via the `--config` option.
