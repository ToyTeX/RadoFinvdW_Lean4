import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.BigOperators.FinProd
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Prime.Defs

def def_is_monochromatic
{α β : Type} {n : Nat}
(x : Fin n → α) (coloring : α → β) : Prop :=
∃ (color : β), ∀ (i : Fin n), coloring (x i) = color

def solves
{n : ℕ+} (coeff : Fin n → ℤ) (x : Fin n → ℤ) : Prop :=
∑ (i : Fin n), (coeff i) * (x i) = 0


def def_PR
{n : ℕ+} (coeff : Fin n → ℤ) : Prop :=
∀ (r : ℕ+) (coloring : ℕ+ → Fin r), ∃ (x : Fin n → ℕ+)
(xIsMonochromatic : def_is_monochromatic x coloring),
sorry
--solves coeff (x : Fin n → ℤ)


def def_prime_coloring
{p : ℕ+} (pIsPrime : Nat.Prime p) : ℕ+ → Fin p := by
  intro n
  have divMaxPowLessp : (Nat.divMaxPow n p) % p < p := by sorry
  exact ⟨(Nat.divMaxPow n p) % p, divMaxPowLessp⟩


lemma lemma_coloring_property
{p : ℕ+} (pIsPrime : Nat.Prime p) (n : ℕ+) :
def_prime_coloring pIsPrime n =
  def_prime_coloring pIsPrime (Nat.divMaxPow n p) :=
sorry

theorem thm_finitistic_vdW (k r : ℕ+) :
∃ (N : ℕ+), ∀ (coloring : ℕ+ → Fin r),
∃ (a d : ℕ+),
def_is_monochromatic (fun (i : Fin k) ↦
  ⟨a + i * d, by aesop⟩) coloring :=
by sorry
