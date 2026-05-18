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

/-- There exists a subset of coefficients with
indeces in I that sum to 0 -/
def has_zero_subsum
{n : ℕ+} (coeff : Fin n → ℤ) : Prop :=
  ∃ (I : Finset (Fin n)), I.Nonempty ∧ ∑ i ∈ I, coeff i = 0

/-- A helper function to cast a sequence of positive integers
into a sequence of integers. I wanted to keep the name short
because it is going to be used a lot I feel. -/
def NtoI
{n : ℕ+} (x : Fin (n : ℕ) → ℕ+) : Fin (n : ℕ) → ℤ :=
  fun i ↦ ((x i : ℕ) : ℤ)
end general_definitions

section lemmas_to_be_placed_appropriately


end lemmas_to_be_placed_appropriately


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
/-- Brauer's Theorem: Base case for 1 color -/
lemma lemma_brauer_base (k s : ℕ+) :
  ∃ (N : ℕ+), ∀ (coloring : Fin N → Fin 1),
    ∃ (a d : ℕ+) (color : Fin 1),
      coloring ⟨s * d, by sorry⟩ = color ∧
      ∀ (j : Fin k), coloring ⟨a + j * d, by sorry⟩ = color := by
sorry

/-- Brauer's Theorem: Inductive step -/
lemma lemma_brauer_step (k s r : ℕ+)
  (IH : ∃ (N : ℕ+), ∀ (coloring : Fin N → Fin r),
    ∃ (a d : ℕ+) (color : Fin r),
      coloring ⟨s * d, by sorry⟩ = color ∧
      ∀ (j : Fin k), coloring ⟨a + j * d, by sorry⟩ = color) :
  ∃ (N_next : ℕ+), ∀ (coloring : Fin N_next → Fin (r + 1)),
    -- Now just prove for r + 1
    sorry := by
sorry

/-- Brauer's Theorem (Main Statement) -/
theorem thm_brauer (k s r : ℕ+) :
  ∃ (N : ℕ+), ∀ (coloring : Fin N → Fin r),
    ∃ (a d : ℕ+) (color : Fin r),
      coloring ⟨s * d, by sorry⟩ = color ∧
      ∀ (j : Fin k), coloring ⟨a + j * d, by sorry⟩ = color := by
sorry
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
solves_linear_eqn coeff (NtoI x)

-- Apparently I gotta actually prove this which is as easy as this
lemma lemma_divMaxPow_pos {p : ℕ+} {n : ℕ+} (pIsPrime : Nat.Prime (p : ℕ)) :
  Nat.divMaxPow (n : ℕ) (p : ℕ) > 0 := by
sorry

/-- An important property of the prime coloring: the positive integers
`n` and `n / p^k` have the same color -/
lemma lemma_coloring_property
{p : ℕ+} (pIsPrime : Nat.Prime (p : ℕ)) (n : ℕ+) :
  def_prime_coloring pIsPrime n =
  def_prime_coloring pIsPrime ⟨Nat.divMaxPow (n : ℕ) (p : ℕ), lemma_divMaxPow_pos pIsPrime⟩ := by
sorry

/-- Lemmas saying that for a sequence summing to 0, if not all are 0, one must
be positive. I added the
h_not_all_zero hypothesis to reflect how we went about it in class. -/
lemma lemma_subsum_zero_implies_one_positive
{n : ℕ+} (coeff : Fin (n : ℕ) → ℤ) (I : Finset (Fin (n : ℕ)))
(h_nonempty : I.Nonempty) (h_sum : ∑ i ∈ I, coeff i = 0)
(h_not_all_zero : ∃ i ∈ I, coeff i ≠ 0) :
∃ i ∈ I, coeff i > 0 := by
sorry

/-- Positive linear combination -/
lemma lemma_positive_linear_combo
{n : ℕ+} (coeff : Fin (n : ℕ) → ℤ) (I : Finset (Fin (n : ℕ)))
(h_sum : ∑ i ∈ I, coeff i = 0) (m : ℤ) (i : Fin (n : ℕ)) (hi : i ∈ I) :
∃ (lambda_seq : Fin (n : ℕ) → ℕ), -(coeff i) * m = ∑ j ∈ I, (lambda_seq j : ℤ) * coeff j := by
sorry

/-- Theorem 10: If 0 is a subsum of the coefficients, then E is PR -/
theorem thm_subsum_zero_implies_pr
{n : ℕ+} (coeff : Fin (n : ℕ) → ℤ)
(h_zero_subsum : (0 : ℤ) ∈ def_set_of_subsums coeff) :
def_PR coeff := by
sorry

-- theorem thm_pr_implies_subsum_zero
--TO DO: FORMULATE
--TO DO: SCAFFOLD

end rados_theorem
