-- What even are snoc trees?

-- If we agree that snoclists are the data structure we obtain
-- when we defunctionalise the CPS'd map for lists
-- then snoctrees are Conor's Clowns & Jokers

module SnocTree where

open import Data.Product.Base using (_×_; _,_)
open import Function.Base using (_$_; _∘_; id)

variable
  A B : Set
  R : Set

module List where

  data List> (A : Set) : Set where
    []   : List> A
    _:>_ : A → List> A → List> A

  ------------------------------------------------------------------------
  -- Map, not tail recursive
  map : (A → B) → List> A → List> B
  map f [] = []
  map f (x :> xs) = f x :> map f xs

  ------------------------------------------------------------------------
  -- CPS transformation, now tail-recursive

  mapK' : (A → B) → List> A → (List> B → List> B) → List> B
  mapK' f []        k = k []
  mapK' f (x :> xs) k = mapK' f xs (k ∘ (f x :>_))

  -- We kickstart the computation with the identity continuation
  -- in order to acquire the resulting list
  mapK : (A → B) → List> A → List> B
  mapK f xs = mapK' f xs id

  ------------------------------------------------------------------------
  -- Defunctionalisation: the continuation is only ever modified in
  -- two ways:
  -- 1. In mapK, it is initialised to id
  -- 2. In the step case of mapK', (k ∘ (f x :>_)) composes the previous
  --    continuation k with (f x :>_) in order to "push" (f x) onto the list
  --
  -- So we can model this with two constructors capturing exactly the
  -- arguments needed to perform these transformations:
  -- 1. nothing for Id
  -- 2. the previous continuation and a value of type b to push onto the
  --    list for Push

  -- C B stands for a (List> B → List> B) function
  data C (B : Set) : Set where
    Id   : C B             -- Id corresponds to id
    Push : C B → B → C B   -- Push k b corresponds to (k ∘ (b :>_))

  -- ⟦_⟧ is giving a meaning to this first order piece of
  -- syntax back into a (List> B → List> B) function.
  --     Id   maps to id
  -- and Push maps to the transformation it represented
  ⟦_⟧ : C B → (List> B → List> B)
  ⟦ Id ⟧       = id
  ⟦ Push c b ⟧ = ⟦ c ⟧ ∘ (b :>_)

  -- We can now reimplement mapK' using (C B) instead of
  -- (List> B → List> B), using ⟦_⟧ in the base case to
  -- get the continuation to compute.
  mapC' : (A → B) → List> A → C B → List> B
  mapC' f []        c = ⟦ c ⟧ []
  mapC' f (x :> xs) c = mapC' f xs (Push c (f x))

  mapC :  (A → B) → List> A → List> B
  mapC f xs = mapC' f xs Id


  -- C, Id, Push are a bit obscure. So we rename:
  -- C    to List<
  -- Id   to []
  -- Push to _<:_
  data List< (A : Set) : Set where
    []   : List< A
    _<:_ : List< A → A → List< A

  -- ⟦_⟧ becomes chips
  _<>>_ : List< A → List> A → List> A
  []        <>> bs = bs
  (tl <: b) <>> bs = tl <>> (b :> bs)

  -- Swapping the order of arguments so that we maintain
  -- the left-to-right ordering of values, we finally
  -- obtain the tail recursive map using a snoclist as its
  -- accumulator
  mapS' : (A → B) → List< B → List> A → List> B
  mapS' f bs []        = bs <>> []
  mapS' f bs (a :> as) = mapS' f (bs <: f a) as

  -- and finally
  mapS : (A → B) → List> A → List> B
  mapS f = mapS' f []

module Tree where

  -- Now, if we do the same thing with trees we get:

  data Tree> (A : Set) : Set where
    leaf : Tree> A
    node : A → Tree> A → Tree> A → Tree> A

  map : (A → B) → Tree> A → Tree> B
  map f leaf = leaf
  map f (node x l r) = node (f x) (map f l) (map f r)

  mapK' : (A → B) → Tree> A → (Tree> B → Tree> B) → Tree> B
  mapK' f leaf         k = k $ leaf
  mapK' f (node x l r) k = mapK' f l (λ l' → mapK' f r (k ∘ (node (f x) l')))

  mapK : (A → B) → Tree> A → Tree> B
  mapK f t = mapK' f t id

  -- C A B stands for the continuation (aka a (Tree> B → Tree> B) function)
  -- We kickstart mapK with id (so we get Id)
  data C (A B : Set) : Set where
    Id    : C A B                       -- Id corresponds to id

    -- When we evaluate the left subtree, we have:
    -- 1. already transformed the node and so we have a B
    -- 2. not gotten around to the right subtree and so the continuation
    --    is storing the right subtree of type (Tree> A) together with the
    --    function (A → B) we need to apply to it.
    --    We will eventually get around to evaluating that map once we have
    --    gotten our hands on the transformed left subtree.
    Left  : C A B → B → ((A → B) × Tree> A) → C A B

    -- Once we have evaluated the left subtree, and are turning our eyes
    -- towards the right one, we have
    -- 1. still the already transformed node
    -- 2. the transformed left subtree
    Right : C A B → B → Tree> B → C A B

  -- Given that the continuation now contains further calls to map that
  -- got suspended when we went left, the meaning of the C datatype is
  -- now a bit more subtle and needs to be defined mutually with the
  -- traversal.

  {-# TERMINATING #-}
  ⟦_⟧ : C A B → (Tree> B → Tree> B) -- meaning turning data into continuations
  mapC' : (A → B) → Tree> A → C A B → Tree> B

  ⟦ Id               ⟧ t = t                        -- identity
  ⟦ Left c b (f , r) ⟧ l = mapC' f r (Right c b l)  -- grab the transformed left, transform the right
  ⟦ Right c b l      ⟧ r = ⟦ c ⟧ (node b l r)       -- combine the transformed left & right

  mapC' f leaf         c = ⟦ c ⟧ leaf
  mapC' f (node x l r) c = mapC' f l (Left c (f x) (f , r))
