import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Subsingleton
import Mathlib.Tactic
import Mathlib.Order.Disjoint
import Mathlib.Order.Partition.Basic
set_option linter.style.emptyLine false
set_option linter.style.longLine false
/-
*CONVENTIONS*

_Linear equations_ with coefficients in ℤ are encoded as coefficient lists.
Precisely, a term of type `Fin n → ℤ` is a finite sequence `c_1, …, c_n`.
The linear equation `c_1 * x_1 + ⋯ + c_n * x_n = 0` is encoded by this term.

_Colorings of the positive integers_ are functions `ℕ+ → Fin r`

-/

section general_definitions

-- one line
/- block
comment -/


/-- The finite sequence `x : Fin n → α` is monochromatic with respect
to the coloring `coloring : α → β` if `coloring (x i)` is a constant
function of `i` -/
def def_is_monochromatic
{α β : Type} {n : Nat}
(x : Fin n → α) (coloring : α → β) : Prop :=
∃ (color : β), ∀ (i : Fin n), coloring (x i) = color

/-- The finite set `S : Set α` is monochromatic with respect
to the coloring `coloring : α → β` if `coloring` is a constant function
on `S` -/
def def_is_monochromatic_set
{α β : Type}
(S : Set α) (coloring : α → β) : Prop :=
∃ b : β, ∀ x ∈ S, coloring x = b

/-- The finite sequence `Fin n → ℤ` solves the linear equation
`Fin n → ℤ` if their dot product is equal to zero -/
def solves_linear_eqn
{n : ℕ+} (coeff : Fin n → ℤ) (x : Fin n → ℤ) : Prop :=
∑ (i : Fin n), (coeff i) * (x i) = 0

/-- The set of subsums of a finite sequence `Fin n → ℤ` -/
def def_set_of_subsums
{n : ℕ+} (coeff : Fin n → ℤ) : Set ℤ :=
{ x : ℤ | ∃ (I : Finset (Fin n)), I.Nonempty ∧ (x = ∑ i ∈ I, (coeff i)) }

/- -----------------------------------------------------------------------
PUT COMMENTS ABOVE BUT STILL TRASH ORGANIZATION

Set.finite_univ establishes that the universal set of a finite set (Finset (Fin n)) is automatically
seen as finite because Fin n is finite

Our set is a subset of the image of all finsets under the sum of coefficients function

Actual proof that our set of subsums is a subset of the image under f

You are automatically a member of an image if you are member of domain

A subset of a finite image is finite. We prove that the image of finite set is finite
(in parantheses).Then h_sub proves our set is a subset of this finite set of images, and a subset of
a finite set is finite

Put maybe too many comments to explain what is going on, someone can delete if it's too jarring!!!!!
-/

/-- theorem proving that subsums are a Finset in lean -/
theorem def_set_of_subsums_finite {n : ℕ+} (coeff : Fin n → ℤ) :
    (def_set_of_subsums coeff).Finite := by

  have h_all_finsets : (Set.univ : Set (Finset (Fin n))).Finite := Set.finite_univ

  let f := fun (I : Finset (Fin n)) => ∑ i ∈ I, coeff i

  have h_sub : def_set_of_subsums coeff ⊆ f '' Set.univ := by
    intro x hx
    rcases hx with ⟨I, _, rfl⟩

    exact Set.mem_image_of_mem f (Set.mem_univ I)

  exact Set.Finite.subset (Set.Finite.image f h_all_finsets) h_sub
  ------------------------------------------------------------------------

/-- There exists a subset of coefficients with
indeces in I that sum to 0 -/
def has_zero_subsum
{n : ℕ+} (coeff : Fin n → ℤ) : Prop :=
  ∃ (I : Finset (Fin n)), I.Nonempty ∧ ∑ i ∈ I, coeff i = 0
  -- TODO: USE def_set_of_subsums

/-- A helper function to cast a sequence of positive integers
into a sequence of integers. I wanted to keep the name short
because it is going to be used a lot I feel. -/
def NtoI --TODO: Make more specific
{n : ℕ+} (x : Fin (n : ℕ) → ℕ+) : Fin (n : ℕ) → ℤ :=
  fun i ↦ ((x i : ℕ) : ℤ)
end general_definitions
