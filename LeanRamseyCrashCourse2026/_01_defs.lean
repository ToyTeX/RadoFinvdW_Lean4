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

/-- The finite sequence `x : Fin n → α` is monochromatic with respect
to the coloring `coloring : α → β` if `coloring (x i)` is a constant
function of `i` -/
def def_is_monochromatic
{α β : Type} {n : Nat}
(x : Fin n → α) (coloring : α → β) : Prop :=
∃ (color : β), ∀ (i : Fin n), coloring (x i) = color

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
-/

/- theorem proving that subsums are a Finset in lean -/
end general_definitions
