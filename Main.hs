import Test.QuickCheck

-- Peano natural numbers.
-- A natural number is either Zero or the successor of another
-- natural number.
data Nat = Zero | Succ Nat
    deriving (Show, Eq)

-- Recursive definition of addition over Peano naturals.
addPeano :: Nat -> Nat -> Nat
addPeano Zero n     = n                           -- 0 + n = n
addPeano (Succ m) n = Succ (addPeano m n)         -- S(m) + n = S(m + n)

-- Recursive definition of multiplication over Peano naturals.
mulPeano :: Nat -> Nat -> Nat
mulPeano _ Zero     = Zero                        -- m * 0 = 0
mulPeano m (Succ n) = addPeano (mulPeano m n) m  -- m * S(n) = (m * n) + m

-- Converts a non-negative Int into its Peano representation.
toNat :: Int -> Nat
toNat n
  | n <= 0    = Zero
  | otherwise = Succ (toNat (n - 1))

-- Allows QuickCheck to generate random Peano naturals.
instance Arbitrary Nat where
    arbitrary = do
        n <- choose (0, 20)
        return (toNat n)

-- ∀a ∈ ℕ, a + 0 = a
--
-- Induction on a:
-- Base: a = Zero
--   addPeano Zero Zero = Zero
-- Step: assume addPeano a Zero = a
--   addPeano (Succ a) Zero = Succ (addPeano a Zero) = Succ a
propAddIdentity :: Nat -> Bool
propAddIdentity a =
    addPeano a Zero == a

-- ∀a,b ∈ ℕ, a + S(b) = S(a + b)
--
-- Induction on a:
-- Base: a = Zero
--   addPeano Zero (Succ b) = Succ b = Succ (addPeano Zero b)
-- Step: assume addPeano a (Succ b) = Succ (addPeano a b)
--   addPeano (Succ a) (Succ b)
-- = Succ (addPeano a (Succ b))
-- = Succ (Succ (addPeano a b))
propAddSuccessor :: Nat -> Nat -> Bool
propAddSuccessor a b =
    addPeano a (Succ b) == Succ (addPeano a b)

-- ∀a,b ∈ ℕ, a + b = b + a
--
-- Induction on a:
-- Base: a = Zero
--   addPeano Zero b = b = addPeano b Zero   (using propAddIdentity)
-- Step: assume addPeano a b = addPeano b a
--   addPeano (Succ a) b
-- = Succ (addPeano a b)
-- = Succ (addPeano b a)
-- = addPeano b (Succ a)                     (using propAddSuccessor)
propAddCommutativity :: Nat -> Nat -> Bool
propAddCommutativity a b =
    addPeano a b == addPeano b a

-- ∀a,b,c ∈ ℕ, (a + b) + c = a + (b + c)
--
-- Induction on a:
-- Base: a = Zero
--   addPeano (addPeano Zero b) c = addPeano b c
--   addPeano Zero (addPeano b c) = addPeano b c
-- Step: assume addPeano (addPeano a b) c = addPeano a (addPeano b c)
--   addPeano (addPeano (Succ a) b) c
-- = Succ (addPeano (addPeano a b) c)
-- = Succ (addPeano a (addPeano b c))
propAddAssociativity :: Nat -> Nat -> Nat -> Bool
propAddAssociativity a b c =
    addPeano (addPeano a b) c == addPeano a (addPeano b c)

-- ∀a ∈ ℕ, a · 0 = 0
--
-- This follows directly from the recursive definition of multiplication:
--
--   mulPeano a Zero = Zero
--
-- so no induction is needed.
propMulZero :: Nat -> Bool
propMulZero a =
    mulPeano a Zero == Zero

-- ∀a ∈ ℕ, a · 1 = a
--
-- Since 1 = Succ Zero:
--
--   mulPeano a (Succ Zero)
-- = addPeano (mulPeano a Zero) a        by definition of mulPeano
-- = addPeano Zero a                     by propMulZero
-- = a                                  by definition of addPeano
--
-- so no induction is needed.
propMulRightIdentity :: Nat -> Bool
propMulRightIdentity a =
    mulPeano a (Succ Zero) == a

-- ∀a ∈ ℕ, 1 · a = a
--
-- Induction on a:
-- Base (a=0): mulPeano (Succ Zero) Zero = Zero
-- Step, assuming mulPeano (Succ Zero) a = a:
--   mulPeano (Succ Zero) (Succ a)
-- = addPeano (mulPeano (Succ Zero) a) (Succ Zero)    [def.]
-- = addPeano a (Succ Zero)                           [IH]
-- = Succ (addPeano a Zero)                           [propAddSuccessor]
-- = Succ a                                            [propAddIdentity]
propMulLeftIdentity :: Nat -> Bool
propMulLeftIdentity a =
    mulPeano (Succ Zero) a == a

-- ∀a,b ∈ ℕ, a · b = b · a
--
-- Auxiliary lemma (induction on a): mulPeano (Succ b) a = addPeano a (mulPeano b a)
--   Base (a=0): both sides give Zero.
--   Step: mulPeano (Succ b) (Succ a)
--       = addPeano (mulPeano (Succ b) a) (Succ b)
--       = addPeano (addPeano a (mulPeano b a)) (Succ b)    [IH]
--       = addPeano (Succ a) (addPeano (mulPeano b a) b)    [assoc./comm. of addPeano]
--       = addPeano (Succ a) (mulPeano b (Succ a))          [def. of mulPeano]
--
-- Main proof, by induction on b:
--   Base (b=0): mulPeano a Zero = Zero = mulPeano Zero a    [propMulZero + lemma, case a=0]
--   Step, assuming mulPeano a b = mulPeano b a:
--     mulPeano a (Succ b)
--   = addPeano (mulPeano a b) a       [def.]
--   = addPeano (mulPeano b a) a       [IH]
--   = addPeano a (mulPeano b a)       [propAddCommutativity]
--   = mulPeano (Succ b) a             [auxiliary lemma]
propMulCommutativity :: Nat -> Nat -> Bool
propMulCommutativity a b =
    mulPeano a b == mulPeano b a

-- ∀a,b,c ∈ ℕ, (a · b) · c = a · (b · c)
--
-- Lemma (distributivity, induction on y): mulPeano a (addPeano x y)
--                                        = addPeano (mulPeano a x) (mulPeano a y)
--   Base (y=0): mulPeano a x = addPeano (mulPeano a x) Zero
--   Step: mulPeano a (addPeano x (Succ y))
--       = mulPeano a (Succ (addPeano x y))                    [propAddSuccessor]
--       = addPeano (mulPeano a (addPeano x y)) a               [def.]
--       = addPeano (addPeano (mulPeano a x) (mulPeano a y)) a  [IH]
--       = addPeano (mulPeano a x) (addPeano (mulPeano a y) a)  [propAddAssociativity]
--       = addPeano (mulPeano a x) (mulPeano a (Succ y))        [def.]
--
-- Main proof, by induction on c:
--   Base (c=0): both sides give Zero.
--   Step, assuming mulPeano (mulPeano a b) c = mulPeano a (mulPeano b c):
--     mulPeano (mulPeano a b) (Succ c)
--   = addPeano (mulPeano (mulPeano a b) c) (mulPeano a b)        [def.]
--   = addPeano (mulPeano a (mulPeano b c)) (mulPeano a b)        [IH]
--   = mulPeano a (addPeano (mulPeano b c) b)                     [distributivity]
--   = mulPeano a (mulPeano b (Succ c))                           [def.]
propMulAssociativity :: Nat -> Nat -> Nat -> Bool
propMulAssociativity a b c =
    mulPeano (mulPeano a b) c == mulPeano a (mulPeano b c)

main :: IO ()
main = do
    quickCheck propAddIdentity
    quickCheck propAddSuccessor
    quickCheck propAddCommutativity
    quickCheck propAddAssociativity

    quickCheck propMulZero
    quickCheck propMulRightIdentity
    quickCheck propMulLeftIdentity
    quickCheck propMulCommutativity
    quickCheck propMulAssociativity
