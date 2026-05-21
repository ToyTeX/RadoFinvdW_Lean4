import LeanRamseyCrashCourse2026._03_brauer

/-- A linear equation `coeff : Fin n → ℤ` is PR (partition regular) if
for all finite colorings of the positive integers, there exists
a solution `Fin n → ℕ+` to the equation that is monochromatic -/
def def_PR
{n : ℕ+} (coeff : Fin n → ℤ) : Prop :=
∀ (r : ℕ+) (coloring : ℕ+ → Fin r), ∃ (x : Fin n → ℕ+)
(xIsMonochromatic : def_is_monochromatic x coloring),
solves_linear_eqn coeff (NtoI x)

/--
  Assume by contradiction that p ≤ 0, since p ≤ 0 ∧ p ∈ ℕ → p = 0.
  By Nat.not_dvd_divMaxPow, p ∤ Nat.divMaxPow n p → p ∤ 0 → p ≠ 0.
  Contradiction.
--/
lemma lemma_cpos {n p : ℕ+} (pIsPrime : Nat.Prime (p : ℕ)) :
  Nat.divMaxPow (n : ℕ) (p : ℕ) > 0 := by
    by_contra h
    simp_all only [gt_iff_lt, not_lt, nonpos_iff_eq_zero]
    have not_div_p := Nat.not_dvd_divMaxPow (pIsPrime.one_lt) (n.ne_zero)
    simp_all only [dvd_zero, not_true_eq_false]

/-- Given a prime `p`, returns a coloring of the positive integers
`ℕ → Fin p` that is used in the proof of Rado's theorem -/
def def_prime_coloring
{p : ℕ+} (_ : Nat.Prime p) : ℕ+ → Fin p := by
  intro n
  exact ⟨(Nat.divMaxPow n p) % p, by simp [Nat.mod_lt]⟩


/-- Second half of prime coloring theorem, if p^k has already been divided out, it
    cannot be divided again.
--/
lemma lemma_divMaxPow_n_if_not_div (n p : ℕ) :
  ¬(p ∣ n) → (Nat.divMaxPow n p = n) := by
  intro hpn
  unfold Nat.divMaxPow Nat.maxPowDvdDiv
  simp only [ne_eq]
  split
  next h =>
    unfold Nat.maxPowDvdDiv.go
    rw [Nat.dvd_iff_mod_eq_zero] at hpn
    simp_all only [↓reduceDIte]
  next h => simp_all only [not_and, Decidable.not_not]

/-- An important property of the prime coloring: the positive integers
`n` and `n / p^k` have the same color -/
lemma lemma_coloring_property
{p : ℕ+} (pIsPrime : Nat.Prime p) (n : ℕ+):
  def_prime_coloring pIsPrime n =
  def_prime_coloring pIsPrime ⟨Nat.divMaxPow (n : ℕ) (p : ℕ), lemma_cpos pIsPrime⟩
:= by
  unfold def_prime_coloring
  simp only [PNat.mk_coe, Fin.mk.injEq]
  congr 1
  have max_p_divided := Nat.not_dvd_divMaxPow (pIsPrime.one_lt) (n.ne_zero)
  have cancel_division := lemma_divMaxPow_n_if_not_div (Nat.divMaxPow n p) p
  have remove_redundant_div := cancel_division max_p_divided
  simp [remove_redundant_div]


lemma div_n_by_pow_p {p k n : ℕ} (hk : k ≤ padicValNat p n) : p^k ∣ n := by
  exact dvd_trans (pow_dvd_pow p hk) pow_padicValNat_dvd


def NtoI' --TODO: Make more specific
{n : ℕ+} (x : Fin (n : ℕ) → ℕ) : Fin (n : ℕ) → ℤ :=
  fun i ↦ ((x i : ℕ) : ℤ)

def solves_linear_eqn_modular
{n  : ℕ+} (coeff : Fin n → ℤ) (x : Fin n → ℤ ) (p:ℕ) :=
  ∑ (i : Fin n), ((coeff i) * (x i)) ≡ 0 [ZMOD p]

def solves_linear_eqn_modular_sum_equivelence
{n  : ℕ+} (coeff : Fin n → ℤ) (x : Fin n → ℤ)  (p:ℕ) (c:ℕ) :=
0 ≡ ∑ (i : Fin n), ((coeff i) * (x i)) [ZMOD p] ∧
∑ (i : Fin n), ((coeff i) * (x i)) ≡ c * ∑ (i : Fin n), (coeff i) [ZMOD p]

def modular_sum_final_result
 {n : ℕ+} (coeff : Fin n → ℤ) (x : Fin n → ℤ) (p : ℕ):=
 ∑ (i : Fin n), (coeff i) ≡  0[ZMOD p]

lemma subsums_finite {n : ℕ+} (coeff : Fin n → ℤ) : (def_set_of_subsums coeff).Finite := by
  apply Set.Finite.subset (Set.finite_range (fun I : Finset (Fin n) => ∑ i ∈ I, coeff i))
  rintro x ⟨I, _, rfl⟩
  exact ⟨I, rfl⟩

theorem thm_pr_implies_subsum_zero
{n : ℕ+} (coeff : Fin n → ℤ)
(h_PR : def_PR coeff) :
(0 : ℤ) ∈ def_set_of_subsums coeff := by
  by_contra negationOfGoal

  let primeSource :
  ∃ (p : ℕ+) (p_is_prime : Nat.Prime p), ∀ a ∈ def_set_of_subsums coeff, ¬ (a % p = 0) := by
    let set_of_subsums := (def_set_of_subsums_finite coeff).toFinset
    let max_of_subsums := set_of_subsums.sup Int.natAbs
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes ((max_of_subsums : ℕ) + 1)
    let p_pos : 0 < p := hp_prime.pos
    use ⟨p, p_pos⟩
    use hp_prime

    intro a h_a_is_subsum

    rcases eq_or_ne a 0 with rfl | ha_ne
    · trivial
    · let h_p_gt : max_of_subsums < p := by omega
      let h_a_pos : 0 < Int.natAbs a := by exact Int.natAbs_pos.mpr ha_ne
      let h_in_finset : a ∈ set_of_subsums := by
          change a ∈ (def_set_of_subsums_finite coeff).toFinset
          exact (Set.Finite.mem_toFinset (def_set_of_subsums_finite coeff)).mpr h_a_is_subsum

      by_contra h_mod_zero

      let h_dvd : (p : ℤ) ∣ a := by
        exact Int.dvd_iff_emod_eq_zero.mpr h_mod_zero

      let h_a_le_max : a.natAbs ≤ max_of_subsums := by
        exact Finset.le_sup h_in_finset

      have h_p_le_a : p ≤ a.natAbs := by
        have h_dvd_nat : p ∣ a.natAbs := Int.natAbs_dvd_natAbs.mpr h_dvd
        exact Nat.le_of_dvd h_a_pos h_dvd_nat
      omega


  obtain ⟨p, p_is_prime, rest⟩ := primeSource

  let fp := def_prime_coloring p_is_prime
  let PR_implication :
  ∃ (S : Fin n → ℕ+)
  (proofmono: def_is_monochromatic S fp), solves_linear_eqn coeff (NtoI S) := by
    sorry

  obtain ⟨S ,proofmono, linear_proof⟩  := PR_implication
  --PR implication :  ∃ monoC {Sn} st a1s1 + ... + ansn = 0 := sorry

  have existsMin : ∃ (m : ℕ+),
  (∃ (i : Fin n), padicValNat p (S i) = m)
  ∧ (∀ (i : Fin n), padicValNat p (S i) ≥ m) := by
    let m := (5 : ℕ+)
    use m


    sorry
  -- Proof: define m to be the minimum of padicValNat p (S i).
  obtain ⟨m, padic, padicinequality⟩ :=  existsMin

  --let m := Finset.inf hI (fun i => ν p (s i))
  --let m := min_i(ν_p(s_i))
 --def padicValNat(p n : ℕ) :
  have Function_of_S'_i : ∃ (S' : Fin n → ℕ+), ∀ (i : Fin n), (S i) = (S' i) * (p : ℕ)^(m : ℕ) := sorry
  -- USE div_n_by_pow_p

  obtain ⟨S' , formula⟩ := Function_of_S'_i

  -- siPrimesArePositiveIntegers : s′1,..., s′n ∈ N := sorry
  -- linearsumzero : a1s′1 +...+ ans′n = 0; := sorry
  have first_claim_second_claim: ∃ (S' : Fin n → ℕ) , (solves_linear_eqn coeff (NtoI' S')) := sorry

-- colormapping : ∃ c∈ {1,...,p − 1} ∀ i ∈ {1,..,n} ,fp(s′i) = c := sorry
  have third_claim: ∃c : ℕ , c ∈ Finset.Icc (1:ℕ) (p-1) ∧ ∀ i :Fin n , fp (S' i) = c := sorry
  obtain ⟨c , c_prop⟩ := third_claim
--have colormapping

--let J := J = {i ∈ {1,..., n} | vp(si) < m}
  let J := {i : Fin n |  padicValNat p (S i) < m }

  --let I :=  {i ∈ {1,...,n} | νp(si) = m}
  let I := {i : Fin n | padicValNat p (S i) = m}



  have  I_not_empty :  I.Nonempty  := sorry
  have  I_modular :  ∀ i ∈ I, S' i ≡ c[MOD p] := sorry
  have  J_modular :  ∀ j ∈ J, S' j ≡ 0 [MOD p] := sorry

  -- I_not_empty : I ≠ ∅ := sorry
  -- I_modular :   ∀ i ∈ I, s′i ≡ c(mod p) := sorry
  -- J_modular :  := sorry ∀ j ∈ J, s′j ≡ 0 (mod p) := sorry

  -- have results_for_linear : a1s′1 +...+ ans′n ≡ 0 modulo p := sorry
  have results_from_linear : solves_linear_eqn_modular coeff (NtoI S') (p) := sorry

  -- have results1_from_I_J : 0 ≡ a1s′1 +...+ ans′n ≡ ∑ ais′i ≡ c∑ ai (mod p) ;= sorry
  have results1_from_I_J : solves_linear_eqn_modular_sum_equivelence coeff (NtoI S') p c := sorry

  -- have result2_from_I_J : ∑ ai ≡ 0 (mod p) := sorry
  have result2_from_I_J :   (modular_sum_final_result coeff (NtoI S')) p   := sorry

  -- have finale : stuff :=
  --HAVE P DIVED THE SUB SUM
  --HAVE P DOES NOT DIVIED THE SUBSUM
  sorry





lemma lemma_sum_apply_split (len : ℕ) (f : ℕ → ℕ) (left : Finset <| Fin len)
  (right : Finset <| Fin len) (hp : Disjoint left right) :
  (∑ (i ∈ left ∪ right), f i) = (∑ (i ∈ left), f i + ∑ (i ∈ right), f i)
:= by
  simp_all only [Finset.sum_union]

-- Fintype.sum_empty // sum of emtpy set is 0
-- Finset.sum_union // paritioning the set into two pieces
--


lemma lemma_subsum_zero_implies_one_positive
  {n : ℕ+} (finite_seq_coeff : ( (Fin n) → ℤ) )
  (h_sum : ∑ i : Fin (n : ℕ), finite_seq_coeff i = 0)
  (h_not_all_zero : ∃ i : Fin (n : ℕ), finite_seq_coeff i ≠ 0) :
  (∃ i : Fin (n : ℕ), finite_seq_coeff i > 0):= by
    by_contra h_contra
    push Not at h_contra

    let all_outputs := (Finset.univ : (Finset $ Fin n)).image finite_seq_coeff
    let eq_zero := (all_outputs.filter <| fun x ↦ x = 0)
    let lt_zero := (all_outputs.filter <| fun x ↦ x < 0)
    let gt_zero := (all_outputs.filter <| fun x ↦ x > 0)

    have sum_all_eq_0: ∑ i, finite_seq_coeff i = 0 → (∑ (k ∈ lt_zero), k + ∑ (k ∈ eq_zero), k + ∑ (k ∈ gt_zero), k) = 0 := by
      unfold eq_zero lt_zero gt_zero all_outputs
      sorry
    sorry

-- lemma lemma_subsum_zero_implies_one_positive
--   {n : ℕ+} (finite_seq_coeff : ( (Fin n) → ℤ) )
--   (h_sum : ∑ i : Fin (n : ℕ), finite_seq_coeff i = 0)
--   (h_not_all_zero : ∃ i : Fin (n : ℕ), finite_seq_coeff i ≠ 0) :
--   (∃ i : Fin (n : ℕ), finite_seq_coeff i > 0):= by
--     by_contra h_contra
--     push Not at h_contra

--     have all_outputs := (Finset.univ : (Finset $ Fin n)).image finite_seq_coeff
--     let eq_zero := (all_outputs.filter <| fun x ↦ x = 0)
--     let lt_zero := (all_outputs.filter <| fun x ↦ x < 0)
--     let gt_zero := (all_outputs.filter <| fun x ↦ x < 0)

--     have sum_all_eq_0: ∑ (k ∈ all_outputs), k = 0 := by
--       simp_all only [ne_eq]



--     rcases lt_or_eq_of_le (h_contra i) with hi_neg | hi_zero
--     ·
--       -- Construct a finset with finite_seq_coeff applied



--       calc
--         ∑ (k ∈ all_outputs), k = 0 := by
--           sorry
--         ∑ (i ∈ all_outputs) = ∑ (i ∈ eq_zero ⋃ kt_zero) := by
--           sorry
--         ∑ (i ∈ eq_zero ⋃ kt_zero) = (∑ (i ∈ left), i + ∑ (i ∈ right), i) := by
--           sorry
--         _ := sorry
--       sorry

--     · simp_all only [ne_eq, not_true_eq_false]

    /- Scaffolding suggests: try linear arithmatic module to try and force this into two inequality
    cases, where if it is all equal to zero, then all terms are equal to zero, which contras
    hypothesis
    Otherwise, if its all less than zero, sum of all negatives + zeros is negative. Total sum is
    said to be zero. Difference is a contradiction if no positives exist by linarith. -/

/-- Positive linear combination -/
lemma lemma_positive_linear_combo
{n : ℕ+} (coeff : Fin n → ℤ) (I : Finset (Fin (n : ℕ)))
(h_sum : ∑ i ∈ I, coeff i = 0) (m : ℤ) (i : Fin (n : ℕ)) (hi : i ∈ I) :
∃ (lambda_seq : Fin (n : ℕ) → ℕ), -(coeff i) * m = ∑ j ∈ I, (lambda_seq j : ℤ) * coeff j := by
sorry


lemma max_value
{α : Type} (f : α → ℤ) {I : Set α} (hI : I.Finite) :
∃ (x : α), x ∈ I ∧ (∀ (x' : α), x' ∈ I → f (x') ≤ f x) := sorry

-- If 0 is a subsum of the coefficients, then E is PR
theorem thm_subsum_zero_implies_pr
{n : ℕ+} (coeff : Fin n → ℤ)
(h_zero_subsum : (0 : ℤ) ∈ def_set_of_subsums coeff) :
def_PR coeff := by
  unfold def_PR
  intro r coloring


  --unfold def_set_of_subsums at h_zero_subsum

  obtain ⟨I,I_none_empty,I_subsum⟩ :=  h_zero_subsum

  have assumption_from_Th19 : ∃ (i' : I), (coeff i'≥ 1)  := by sorry

  obtain ⟨i'⟩ := assumption_from_Th19
  let  s := coeff i'

  let J := { i : Fin n | i ∉ I}

  let aJ := ∑ (j : J), (coeff j)

  have assumption_from_Th20 : ∃ (t : Fin n → ℕ) ,(-s * aJ = ∑ (i ∈ I), (t i) *(coeff i)) := sorry

  obtain ⟨t,ht⟩ := assumption_from_Th20

  have results_from_Th20 : ∃   (j :J), ∑(i : I),  t i * (coeff i) +∑ (j : J), s * (coeff j) = -s* aJ + s*aJ  := sorry

  obtain ⟨j,hj⟩ := results_from_Th20

  have after_results : ∀  (c d :  ℤ)  , ∑(i : I), ( c + d * t i ) * (coeff i) + ∑ (j : J), d * s * (coeff j) = 0 := sorry

  have emax : ∃(i : I), ∀ (j : I), t j ≤ t i := by
    have I_empt: Nonempty I := I_none_empty.to_subtype
    exact Finite.exists_max (fun (i : I) => t i)

  obtain ⟨i,hi⟩ :=  emax

  let k := 1 + t i



  sorry
