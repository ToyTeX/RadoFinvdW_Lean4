import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.BigOperators.FinProd
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Prime.Defs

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

end general_definitions


section finitistic_vdw_from_hales_jewett

/-- The finitistic van der Waerden theorem -/
theorem thm_finitistic_vdW
(k r : ℕ+) :
∃ (N : ℕ+), ∀ (coloring : ℕ+ → Fin r), ∃ (a d : ℕ+),
def_is_monochromatic (fun (i : Fin k) ↦
  ⟨a + i * d, by aesop⟩) coloring :=
by sorry

--TO DO: UNDERSTAND OUTPUT FROM HALES-JEWETT IN MATHLIB,
-- THEN WRITE PROOF IN OVERLEAF USING THAT NOTATION
--TO DO: SCAFFOLD PROOF FROM HALES-JEWETT IN MATHLIB

end finitistic_vdw_from_hales_jewett


section brauers_theorem

-- theorem thm_brauer
-- TO DO: FORMULATE (USE VDW AS MODEL)
-- TO DO: SCAFFOLD INDUCTION ARGUMENT TO PROVE FROM thm_finitistic_vdW

end brauers_theorem


section rados_theorem

/-- A linear equation `coeff : Fin n → ℤ` is PR (partition regular) if
for all finite colorings of the positive integers, there exists
a solution `Fin n → ℕ+` to the equation that is monochromatic -/
def def_PR
{n : ℕ+} (coeff : Fin n → ℤ) : Prop :=
∀ (r : ℕ+) (coloring : ℕ+ → Fin r), ∃ (x : Fin n → ℕ+)
(xIsMonochromatic : def_is_monochromatic x coloring),
sorry
--solves coeff (x : Fin n → ℤ)
--TO DO: FIX

/-- The finite sequence `Fin n → ℤ` solves the linear equation
`Fin n → ℤ` if their dot product is equal to zero -/
def solves_linear_eqn
{n : ℕ+} (coeff : Fin n → ℤ) (x : Fin n → ℤ) : Prop :=
∑ (i : Fin n), (coeff i) * (x i) = 0

/-- The set of subsums of a finite sequence `Fin n → ℤ` -/
def def_set_of_subsums
{n : ℕ+} (coeff : Fin n → ℤ) : Set ℤ :=
{ x : ℤ | ∃ (I : Finset (Fin n)), I.Nonempty ∧ (x = ∑ i ∈ I, (coeff i)) }

/-- Given a prime `p`, returns a coloring of the positive integers
`ℕ → Fin p` that is used in the proof of Rado's theorem -/
def def_prime_coloring
{p : ℕ+} (_ : Nat.Prime p) : ℕ+ → Fin p := by
  intro n
  exact ⟨(Nat.divMaxPow n p) % p, by simp [Nat.mod_lt]⟩

/-- An important property of the prime coloring: the positive integers
`n` and `n / p^k` have the same color -/
lemma lemma_coloring_property
{p : ℕ+} (pIsPrime : Nat.Prime p) (n : ℕ+) :
  def_prime_coloring pIsPrime n =
  def_prime_coloring pIsPrime (Nat.divMaxPow n p) := by
sorry
--TO DO: MAKE Nat.divMaxPow n p A POSITIVE INTEGER

-- theorem thm_pr_implies_subsum_zero
--TO DO: FORMULATE
--TO DO: SCAFFOLD

end rados_theorem
