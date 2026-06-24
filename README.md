# Peano Naturals in Haskell
> [!IMPORTANT]
> Personal exercise — exploring how inductive definitions and proofs map onto a recursive data type in Haskell.

## Peano naturals

Defines the naturals from a small set of rules, without assuming any prior notion of "number":

1. `Zero` is a natural number.
2. Every natural number `n` has a successor `S(n)` ("n + 1").
3. Different numbers have different successors; zero is never a successor.
4. Every natural number is either `Zero` or the successor of another.
5. Induction: if a property holds for `Zero`, and holds for `S(n)` whenever it holds for `n`, it holds for every natural number.

So every natural number is built by applying `Succ` to `Zero` repeatedly:

```haskell
0 = Zero
1 = Succ Zero
2 = Succ (Succ Zero)
3 = Succ (Succ (Succ Zero))
```

This unary representation is not practical for real arithmetic, but it is useful for studying recursive definitions and inductive proofs.
Addition and multiplication are defined recursively on top of the successor structure:

```
m + 0      = m
m + S(n)   = S(m + n)
m * 0      = 0
m * S(n)   = (m * n) + m
```

Commutativity, associativity, and identity all have to be derived from these two equations by induction — they're theorems, not definitions.

## QuickCheck and the proof
QuickCheck generates a finite number of random Nat values (capped at 0–20 here) and checks each equation against them — it can't prove a property for all naturals, only fail to find a counterexample among the cases tried. It catches a wrong statement of a property (typo, flipped argument, misplaced operand) before writing the real proof.

> [!NOTE]
> The real proof is the induction in the comment above each property. Associativity of addition, for example:

- **Base** (`a = Zero`): both sides reduce to `b + c` by the first clause of `addPeano`.
- **Step** (`a = Succ a'`): assuming the property for `a'`, unfolding `addPeano` on both sides reduces the goal to `Succ ((a' + b) + c) = Succ (a' + (b + c))`, which follows from that assumption.

## Properties tested
**Addition**
- `propAddIdentity` — `n + 0 = n`
- `propAddSuccessor` — `a + S(b) = S(a + b)`
- `propAddCommutativity` — `a + b = b + a`
- `propAddAssociativity` — `(a + b) + c = a + (b + c)`
**Multiplication**
- `propMulZero` — `a * 0 = 0`
- `propMulRightIdentity` — `a * 1 = a`
- `propMulLeftIdentity` — `1 * a = a`
- `propMulCommutativity` — `a * b = b * a`
- `propMulAssociativity` — `(a * b) * c = a * (b * c)`

Each property is preceded in the source by a proof sketch by induction.

## Running
```bash
ghc -o peano PeanoProofs.hs
./peano
```
or:
```bash
runghc PeanoProofs.hs
```
> [!IMPORTANT]
> Requires GHC and the QuickCheck package (`cabal install QuickCheck` or via Stack).
