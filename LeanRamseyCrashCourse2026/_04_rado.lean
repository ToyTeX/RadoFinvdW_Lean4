import LeanRamseyCrashCourse2026._03_brauer

/-- A linear equation `coeff : Fin n → ℤ` is PR (partition regular) if
for all finite colorings of the positive integers, there exists
a solution `Fin n → ℕ+` to the equation that is monochromatic -/
def def_PR
{n : ℕ+} (coeff : Fin n → ℤ) : Prop :=
∀ (r : ℕ+) (coloring : ℕ+ → Fin r), ∃ (x : Fin n → ℕ+)
(xIsMonochromatic : def_is_monochromatic x coloring),
solves_linear_eqn coeff (NtoI x)

-- This needs to be proven, it just says that dividing by max pow keeps it positive
lemma lemma_divMaxPow_pos {p : ℕ+} {n : ℕ+} (pIsPrime : Nat.Prime (p : ℕ)) :
  Nat.divMaxPow (n : ℕ) (p : ℕ) > 0 := by sorry
-- TODO: PROVE THIS


/-- Given a prime `p`, returns a coloring of the positive integers
`ℕ → Fin p` that is used in the proof of Rado's theorem -/
def def_prime_coloring
{p : ℕ+} (_ : Nat.Prime p) : ℕ+ → Fin p := by
  intro n
  exact ⟨(Nat.divMaxPow n p) % p, by simp [Nat.mod_lt]⟩


/-- An important property of the prime coloring: the positive integers
`n` and `n / p^k` have the same color -/
lemma lemma_coloring_property
{p : ℕ+} (pIsPrime : Nat.Prime (p : ℕ)) (n : ℕ+) :
  def_prime_coloring pIsPrime n =
  def_prime_coloring pIsPrime ⟨Nat.divMaxPow (n : ℕ) (p : ℕ), lemma_divMaxPow_pos pIsPrime⟩ := by
sorry

-- If 0 is a subsum of the coefficients, then E is PR
theorem thm_subsum_zero_implies_pr
{n : ℕ+} (coeff : Fin n → ℤ)
(h_zero_subsum : (0 : ℤ) ∈ def_set_of_subsums coeff) :
def_PR coeff := by
sorry
-- TODO: SCAFFOLD THIS


lemma lemma_subsum_zero_implies_one_positive
  {n : ℕ+} (finite_seq_coeff : ( (Fin n) → ℤ) )
  (h_sum : ∑ i : Fin (n : ℕ), finite_seq_coeff i = 0)
  (h_not_all_zero : ∃ i : Fin (n : ℕ), finite_seq_coeff i ≠ 0) :
  (∃ i : Fin (n : ℕ), finite_seq_coeff i > 0):= by
    by_contra h_contra
    push_neg at h_contra
    sorry

    -- Scaffolding suggests: try linear arithmatic module to try and force this into two inequality cases, where if it is all equal to zero, then all terms are equal to zero, which contras hypothesis
    -- Otherwise, if its all less than zero, sum of all negatives + zeros is negative. Total sum is said to be zero. Difference is a contradiction if no positives exist by linarith.

/-- Positive linear combination -/
lemma lemma_positive_linear_combo
{n : ℕ+} (coeff : Fin n → ℤ) (I : Finset (Fin (n : ℕ)))
(h_sum : ∑ i ∈ I, coeff i = 0) (m : ℤ) (i : Fin (n : ℕ)) (hi : i ∈ I) :
∃ (lambda_seq : Fin (n : ℕ) → ℕ), -(coeff i) * m = ∑ j ∈ I, (lambda_seq j : ℤ) * coeff j := by
sorry
