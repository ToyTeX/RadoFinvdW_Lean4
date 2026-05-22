import LeanRamseyCrashCourse2026._03_brauer
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option linter.style.emptyLine false

/-- A linear equation `coeff : Fin n → ℤ` is PR (partition regular) if
for all finite colorings of the positive integers, there exists
a solution `Fin n → ℕ+` to the equation that is monochromatic -/
def def_PR
{n : ℕ+} (coeff : Fin n → ℤ) : Prop :=
∀ (r : ℕ+) (coloring : ℕ+ → Fin r), ∃ (x : Fin n → ℕ+)
(xIsMonochromatic : def_is_monochromatic x coloring),
solves_linear_eqn coeff (NtoI x)

/-- Assume by contradiction that p ≤ 0, since p ≤ 0 ∧ p ∈ ℕ → p = 0.
  By Nat.not_dvd_divMaxPow, p ∤ Nat.divMaxPow n p → p ∤ 0 → p ≠ 0.
  Contradiction. -/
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
-/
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
{n : ℕ+} (coeff : Fin n → ℤ) (x : Fin n → ℤ) (p : ℕ) :=
  ∑ (i : Fin n), ((coeff i) * (x i)) ≡ 0 [ZMOD p]

def solves_linear_eqn_modular_sum_equivelence
{n : ℕ+} (coeff : Fin n → ℤ) (x : Fin n → ℤ) (p : ℕ) (c : ℕ) (I : Set (Fin n)) :=
0 ≡ ∑ (i : Fin n), ((coeff i) * (x i)) [ZMOD p] ∧
∑ (i : Fin n), ((coeff i) * (x i)) ≡ (c : ℤ) * ∑ i ∈ I.toFinset, (coeff i) [ZMOD p]

 def modular_sum_final_result
 {n  : ℕ+} (coeff : Fin n → ℤ) (x : Fin n → ℤ) (p : ℕ ):=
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
    obtain ⟨S, h_mono, h_solves⟩ := h_PR p fp
    use S

  obtain ⟨S ,proofmono, linear_proof⟩  := PR_implication
  --PR implication :  ∃ monoC {Sn} st a1s1 + ... + ansn = 0 := s orry

  have existsMin : ∃ (m : ℕ),
  (∃ (i : Fin n), padicValNat p (S i) = m)
  ∧ (∀ (i : Fin n), padicValNat p (S i) ≥ m) := by
    let val_set : Finset ℕ := Finset.univ.image (fun i ↦ padicValNat p (S i : ℕ))
    have h_nonempty : val_set.Nonempty := by simp_all only [EuclideanDomain.mod_eq_zero,
    Finset.image_nonempty,
    Finset.univ_nonempty,
    fp, val_set]
    let val_set_min : ℕ := val_set.min' h_nonempty
    use val_set_min

    have h_min_in_set : val_set_min ∈ val_set := Finset.min'_mem val_set h_nonempty

    have h_exists : ∃ (i : Fin n), padicValNat p (S i : ℕ) = val_set_min := by simp_all only [
    EuclideanDomain.mod_eq_zero, Finset.mem_image,
    Finset.mem_univ, true_and, fp, val_set, val_set_min]

    obtain ⟨i, h_eq⟩ := h_exists
    constructor
    · use i
    · intro i_all
      have h_iall_lt : padicValNat ↑p ↑(S i_all) ≥ val_set_min := by
        have h_in_set : padicValNat p (S i_all : ℕ) ∈ val_set := by simp_all only [
          EuclideanDomain.mod_eq_zero,
          Finset.mem_image,
          Finset.mem_univ,
          true_and, exists_apply_eq_apply, fp,
      val_set, val_set_min]
        apply Finset.min'_le
        exact h_in_set
      simp_all only [EuclideanDomain.mod_eq_zero, Finset.mem_image, Finset.mem_univ, true_and,
      ge_iff_le, fp, val_set, val_set_min]

  -- Proof: define m to be the minimum of padicValNat p (S i).
  obtain ⟨m, padic, padicinequality⟩ :=  existsMin

  --let m := Finset.inf hI (fun i => ν p (s i))
  --let m := min_i(ν_p(s_i))
 --def padicValNat(p n : ℕ) :
  let Function_of_S'_i : ∃ (S' : Fin n → ℕ+), ∀ (i : Fin n), (S i) = (S' i) * (p : ℕ)^(m : ℕ) := by
    let S' : Fin n → ℕ+ := fun i ↦
      have h_dvd : (p : ℕ)^m ∣ (S i : ℕ) := div_n_by_pow_p (padicinequality i)
      have h_div_pos : 0 < (S i : ℕ) / (p : ℕ)^m := by
        have h_S_pos : 0 < (S i : ℕ) := (S i).pos
        have h_le : (p : ℕ)^m ≤ (S i : ℕ) := Nat.le_of_dvd h_S_pos h_dvd
        aesop
      ⟨(S i : ℕ) / (p : ℕ)^m, h_div_pos⟩

    use S'
    intro i_all
    have h_dvd : (p : ℕ)^m ∣ (S i_all : ℕ) := div_n_by_pow_p (padicinequality i_all)
    exact Nat.eq_mul_of_div_eq_left h_dvd rfl
  -- USE div_n_by_pow_p

  obtain ⟨S' , formula⟩ := Function_of_S'_i

  -- siPrimesArePositiveIntegers : s′1,..., s′n ∈ N := s orry
  -- linearsumzero : a1s′1 +...+ ans′n = 0; := s orry
  have first_claim_second_claim: ∃ (S' : Fin n → ℕ) , (solves_linear_eqn coeff (NtoI' S')) := by
    let S'_nat : Fin n → ℕ := fun i ↦ (S' i : ℕ)
    use S'_nat

    unfold solves_linear_eqn NtoI at linear_proof

    have h_eq : ∀ i, (S i : ℤ) = (S'_nat i : ℤ) * (p : ℤ) ^ m := by aesop
    have h_sum : (∑ i, coeff i * (S'_nat i : ℤ)) * (p : ℤ) ^ m = 0 := by
      rw [Finset.sum_mul]
      apply Eq.trans _ linear_proof
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc, ← h_eq i]

    aesop

-- colormapping : ∃ c∈ {1,...,p − 1} ∀ i ∈ {1,..,n} ,fp(s′i) = c := s orry
  have third_claim: ∃c : ℕ , c ∈ Finset.Icc (1:ℕ) (p-1) ∧ ∀ i :Fin n , fp (S' i) = c := by
    unfold def_is_monochromatic at proofmono
    obtain ⟨c_fin, h_color_S⟩ := proofmono
    use c_fin

    constructor
    · rw [Finset.mem_Icc]
      constructor
      · have h_not_zero : c_fin.val ≠ 0 := by
          intro h_zero
          have h_mod : (Nat.divMaxPow (S ⟨0, n.pos⟩ : ℕ) (p : ℕ)) % (p : ℕ) = 0 := by calc
            (Nat.divMaxPow (S ⟨0, n.pos⟩ : ℕ) (p : ℕ)) % (p : ℕ)
              = (fp (S ⟨0, n.pos⟩)).val := by rfl
            _ = c_fin.val              := by rw [h_color_S]
            _ = 0                      := h_zero
          have h_dvd := Nat.dvd_of_mod_eq_zero h_mod
          exact Nat.not_dvd_divMaxPow p_is_prime.one_lt (S ⟨0, n.pos⟩).ne_zero h_dvd
        omega
      · omega
    · intro all_i
      have h_original_color : fp (S all_i) = c_fin := h_color_S all_i
      have h_same_color : fp (S' all_i) = fp (S all_i) := by
        have h_prop_S := lemma_coloring_property p_is_prime (S all_i)
        have h_prop_S' := lemma_coloring_property p_is_prime (S' all_i)
        have h_div_eq : Nat.divMaxPow (S all_i : ℕ) p = Nat.divMaxPow (S' all_i : ℕ) p := by
          have h_eq : (S all_i : ℕ) = (S' all_i : ℕ) * (p : ℕ)^m := formula all_i
          rw [h_eq]
          rw [mul_comm]
          apply Nat.divMaxPow_base_pow_mul
          intro h_zero
          have h_pos := p.pos
          omega
        aesop
      subst h_original_color
      simp_all only [EuclideanDomain.mod_eq_zero, ge_iff_le, fp]

  obtain ⟨c , c_prop⟩ := third_claim
--have colormapping
--let J := J = {i ∈ {1,..., n} | vp(si) > m}
  let J := {i : Fin n |  padicValNat p (S i) > m }

  --let I :=  {i ∈ {1,...,n} | νp(si) = m}
  let I := {i : Fin n | padicValNat p (S i) = m}




  have  I_not_empty :  I.Nonempty  := by
    obtain ⟨i_min, h_eq_m⟩ := padic
    use i_min
    simp_all only [EuclideanDomain.mod_eq_zero, ge_iff_le, Finset.mem_Icc]
    simp_all only [Set.mem_setOf_eq, fp, I]

  have I_modular : ∀ i ∈ I, S' i ≡ c [MOD p] := by
    intro all_i all_i_in_I

    -- Prove p does not divide S'_i
    have h_not_dvd : ¬((p : ℕ) ∣ (S' all_i : ℕ)) := by
      intro h_div

      have h_m : padicValNat p (S all_i : ℕ) = m := all_i_in_I
      have h_eq : (S all_i : ℕ) = S' all_i * p^m := formula all_i

      obtain ⟨k, hk⟩ := h_div

      have h_pplus : (p^(m + 1) : ℕ) ∣ (S all_i : ℕ) := by
        rw [h_eq, hk, pow_succ]
        use k
        ring

      rw [← h_m] at h_pplus

      -- Godbless lean search
      have hp_fact : Fact (Nat.Prime (p : ℕ)) := ⟨p_is_prime⟩
      exact pow_succ_padicValNat_not_dvd (S all_i).ne_zero h_pplus

    -- Division does nothing to S'
    have h_div_max : Nat.divMaxPow (S' all_i : ℕ) p = (S' all_i : ℕ) := by
      exact lemma_divMaxPow_n_if_not_div (S' all_i : ℕ) (p : ℕ) h_not_dvd

    -- Calc is one of the few things that makes sense in lean, a rare friend
    have h_calc : S' all_i % p = c := by
      calc S' all_i % (p : ℕ)
        _ = (Nat.divMaxPow (S' all_i : ℕ) p) % p := by rw [h_div_max]
        _ = (fp (S' all_i) : ℕ) := by rfl
          -- This aligns perfectly with def_prime_coloring
        _ = c := by rw [c_prop.right all_i]
          -- have to hunt all over the place to find these proofs in here

    have h_c_mod : c % p = c := by
      -- c < p by "we alraedy solved this"
      apply Nat.mod_eq_of_lt
      have h_bounds := c_prop.left
      grind

    change Nat.ModEq p (S' all_i : ℕ) c
    dsimp [Nat.ModEq]
    rw [h_calc, h_c_mod]

  -- borderline copy paste of the above idea for proving p doesn't divide S'
  have  J_modular :  ∀ j ∈ J, S' j ≡ 0 [MOD p] := by
    intro all_j all_j_in_J
    have h_dvd : (p : ℕ) ∣ (S' all_j : ℕ) := by
      have h_pow_dvd : (p : ℕ)^(m + 1) ∣ (S all_j : ℕ) := div_n_by_pow_p all_j_in_J
      have h_eq : (S all_j : ℕ) = S' all_j * p^m := formula all_j
      rw [h_eq] at h_pow_dvd

      obtain ⟨k, hk⟩ := h_pow_dvd
      use k

      have expand_s : (S' all_j : ℕ) * p^m = (p * k) * p^m := by
        rw [hk, pow_succ]
        ring

      exact Nat.eq_of_mul_eq_mul_right (by positivity) expand_s

    exact Nat.modEq_zero_iff_dvd.mpr h_dvd

  -- I_not_empty : I ≠ ∅ := s orry
  -- I_modular :   ∀ i ∈ I, s′i ≡ c(mod p) := s orry
  -- J_modular :  := s orry ∀ j ∈ J, s′j ≡ 0 (mod p) := s orry

  -- have results_for_linear : a1s′1 +...+ ans′n ≡ 0 modulo p := s orry
  have results_from_linear : solves_linear_eqn_modular coeff (NtoI S') (p) := by
    unfold solves_linear_eqn_modular NtoI
    unfold solves_linear_eqn NtoI at linear_proof

    simp_all only [EuclideanDomain.mod_eq_zero, ge_iff_le, Finset.mem_Icc]

    have h_eq : ∀ i, (S i : ℤ) = (S' i : ℤ) * (p : ℤ) ^ m := by aesop
    have h_sum : (∑ i, coeff i * (S' i : ℤ)) * (p : ℤ) ^ m = 0 := by
      rw [Finset.sum_mul]
      apply Eq.trans _ linear_proof
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc, ← h_eq i]
      simp_all only [Nat.cast_mul, Nat.cast_pow,
      Set.mem_setOf_eq, gt_iff_lt, implies_true, Finset.mem_univ, fp, I, J]
    aesop
  -- have results1_from_I_J : 0 ≡ a1s′1 +...+ ans′n ≡ ∑ ais′i ≡ c∑ ai (mod p) ;= s orry

  have results1_from_I_J : solves_linear_eqn_modular_sum_equivelence coeff (NtoI S') p c I := by
    unfold solves_linear_eqn_modular_sum_equivelence NtoI
    unfold solves_linear_eqn NtoI at linear_proof
    unfold solves_linear_eqn_modular NtoI at results_from_linear

    constructor
    · symm
      aesop
    · have I_m := I_modular
      have J_m := J_modular
      have h_partition : J = Iᶜ  := by
        ext i
        unfold I J
        simp_all only [EuclideanDomain.mod_eq_zero, Nat.cast_mul, Nat.cast_pow, ge_iff_le,
          Finset.mem_Icc, implies_true, gt_iff_lt, Set.mem_setOf_eq]
        constructor
        · aesop
        · grind

      have h_split : ∑ i, coeff i * (S' i : ℤ) = ∑ i ∈ I.toFinset, coeff i * (S' i : ℤ) + ∑ j ∈ J.toFinset, coeff j * (S' j : ℤ) := by
        rw [← Finset.sum_union]
        simp_all
        · rw [Finset.disjoint_left]
          intro x hx_I hx_J
          unfold I at hx_I
          unfold J at hx_J
          simp_all

      rw [h_split]

      sorry

  -- have result2_from_I_J : ∑ (i: I), coeff i ≡ 0 (mod p) := s orry
  have result2_from_I_J :   (modular_sum_final_result coeff (NtoI S')) p := by
    unfold modular_sum_final_result
    unfold solves_linear_eqn_modular NtoI at results_from_linear
    unfold solves_linear_eqn_modular_sum_equivelence at results1_from_I_J


    sorry

  --have p_diveds_subsum :    ∀ a ∈ def_set_of_subsums coeff, (a % p = 0) := s orry
  --have p_ndiveds_subsum :    ∀ a ∈ def_set_of_subsums coeff, ¬ (a % p = 0) := s orry
  sorry

structure SplitDisjoint {n : ℕ+} (set : Finset <| Fin n) (f : Fin n → Prop) (univ_f : Fin n → Prop) where
  left : Finset (Fin n)
  right : Finset (Fin n)
  h_disjoint : Disjoint left right
  h_union: left ∪ right = set
  h_left_promise: (∀ x ∈ left, f x) ∧ (∀ x ∈ left, univ_f x)
  h_right_promise: (∀ x ∈ right, ¬f x) ∧ (∀ x ∈ right, univ_f x)

def lemma_binary_partition
  {n : ℕ+} {univ_f : Fin n → Prop} {set : Finset <| Fin n} (univ_promise : ∀ x ∈ set, univ_f x)
  (f : Fin n → Prop) [DecidablePred f] : (SplitDisjoint set f univ_f) := by
    let left := set.filter fun x ↦ f x
    let right := set.filter fun x ↦ ¬ f x
    let disjoint := Finset.disjoint_filter_filter_not set set <| fun x ↦ f x
    let combines_to_univ := Finset.filter_union_filter_not_eq f set
    let left_promise: (∀ x ∈ left, f x) ∧ (∀ x ∈ left, (univ_f x)) := by
      simp_all only [Finset.mem_filter, implies_true, and_self, left]
    let right_promise: (∀ x ∈ right, ¬f x) ∧ (∀ x ∈ right, univ_f x) := by
      simp_all only [Finset.mem_filter, not_false_eq_true, implies_true, and_self, right]
    exact ⟨left, right, disjoint, combines_to_univ, left_promise, right_promise⟩

def true_for_finset {n : ℕ+} (set: Finset <| Fin n) : ∀ x ∈ set, (fun x ↦ x = x) x := by
  intro x a
  simp_all only

lemma lemma_subsum_zero_implies_one_positive
  {n : ℕ+} {set: Finset <| Fin n} (finite_seq_coeff : ( (Fin n) → ℤ) )
  (h_sum : ∑ i ∈ set, finite_seq_coeff i = 0)
  (h_not_all_zero : ∃ i ∈ set, finite_seq_coeff i ≠ 0) :
  (∃ i ∈ set, finite_seq_coeff i > 0) := by
    -- This proof follows by intimidation (and verification)
    by_contra h_contra
    push Not at h_contra
    let all_outputs := (set : (Finset <| Fin n))
    let ⟨gt_zero, le_zero, gt_le_0_disj, gt_le_0_union, gt_promise, le_promise⟩ :=
      lemma_binary_partition (true_for_finset all_outputs) <| fun x ↦ finite_seq_coeff x > 0
    let ⟨eq_zero, lt_zero, lt_eq_0_disj, lt_eq_0_union, eq_promise, lt_promise⟩ :=
      lemma_binary_partition le_promise.1 <| fun x ↦ finite_seq_coeff x = 0

    have equal_subsets: (∑ (i ∈ all_outputs), finite_seq_coeff i) =
      (∑ (i ∈ gt_zero ∪ eq_zero ∪ lt_zero), finite_seq_coeff i)
    := by
      subst gt_le_0_union lt_eq_0_union
      simp_all only [gt_iff_lt, implies_true, and_true, Finset.mem_union, true_or, not_false_eq_true, or_true,
        Finset.disjoint_union_right, not_lt, and_self, ne_eq, Finset.union_assoc, all_outputs]

    have expand_subsets_over_sum: (∑ (i ∈ gt_zero ∪ eq_zero ∪ lt_zero), finite_seq_coeff i) =
      (∑ (i ∈ gt_zero), finite_seq_coeff i + ∑ (i ∈ eq_zero), finite_seq_coeff i +
      ∑ (i ∈ lt_zero), finite_seq_coeff i)
    := by
      have := Finset.sum_union (f := finite_seq_coeff) gt_le_0_disj
      have := Finset.sum_union (f := finite_seq_coeff) lt_eq_0_disj
      grind only

    have sum_zero_eq_zero: ∑ x ∈ eq_zero, finite_seq_coeff x = 0 := by
      have ⟨eq_zero_promise, _⟩ := eq_promise
      simp_all only [ne_eq, gt_iff_lt, implies_true, and_true, not_lt, and_self,
        lt_self_iff_false, not_false_eq_true, Finset.union_assoc, Finset.sum_const_zero,
        add_zero]

    have set_gt_zero_is_empty : gt_zero = ∅ := by
      grind only [← Finset.notMem_empty, = Finset.mem_union]

    have sum_gt_zero_is_zero : ∑ (i ∈ ∅), finite_seq_coeff i = 0 := Finset.sum_empty

    rw [equal_subsets, expand_subsets_over_sum, sum_zero_eq_zero,
        set_gt_zero_is_empty, Finset.sum_empty] at h_sum

    have h_right_promise_all_outputs : (∃ i, finite_seq_coeff i ≠ 0)
      → (∃ i ∈ le_zero, finite_seq_coeff i ≠ 0)
    := by
      intro a
      subst lt_eq_0_union set_gt_zero_is_empty
      simp_all only [ne_eq, add_zero, zero_add, Finset.sum_const_zero, Finset.sum_empty,
        Finset.mem_union, gt_iff_lt, not_lt, implies_true, Finset.notMem_empty, IsEmpty.forall_iff,
        Finset.empty_union,Finset.disjoint_union_right, Finset.disjoint_empty_left, and_self,
        all_outputs]

    have lt_zero_not_zero : (∃ i ∈ set, finite_seq_coeff i ≠ 0) →
      (∃ i ∈ lt_zero, finite_seq_coeff i ≠ 0)
    := by
      intro a
      subst lt_eq_0_union set_gt_zero_is_empty
      simp_all only [ne_eq, add_zero, Finset.mem_union, or_true, zero_add, true_or, and_true,
        gt_iff_lt, not_false_eq_true, implies_true, Finset.sum_const_zero, Finset.sum_empty,
        not_lt, and_self, Finset.notMem_empty, IsEmpty.forall_iff,
        Finset.empty_union, Finset.disjoint_union_right,
        Finset.disjoint_empty_left, all_outputs]
      subst gt_le_0_union
      simp_all only [Finset.mem_union, implies_true, forall_exists_index]
      obtain ⟨w, h⟩ := a
      obtain ⟨left, right⟩ := h
      cases left with
      | inl h => simp_all only [not_true_eq_false]
      | inr h_1 =>
        simp_all only [not_false_eq_true]
        apply Exists.intro
        · apply And.intro
          · exact h_1
          · simp_all only [not_false_eq_true]

    apply lt_zero_not_zero at h_not_all_zero
    have lt_zero_sum_lt_zero: ∑ (x ∈ lt_zero), finite_seq_coeff x < 0 := by
      exact Finset.sum_neg (by grind only) (by grind only [= Finset.nonempty_def])

    subst lt_eq_0_union set_gt_zero_is_empty
    simp_all only [add_zero, Finset.mem_union, or_true, zero_add, true_or, gt_iff_lt,
      implies_true, Finset.sum_const_zero, Finset.sum_empty, ne_eq, lt_self_iff_false]

/-- Positive linear combination -/
lemma lemma_positive_linear_combo
{n : ℕ+} (coeff : Fin n → ℤ) (I : Finset (Fin (n : ℕ)))
(h_sum : ∑ i ∈ I, coeff i = 0) (m : ℤ) (i : Fin (n : ℕ)) (hi : i ∈ I) :
∃ (lambda_seq : Fin (n : ℕ) → ℕ), -(coeff i) * m = ∑ j ∈ I, (lambda_seq j : ℤ) * coeff j := by
  sorry
   -- ∀ i ∈ I, def s_i (j : ℤ) : ℤ := if j = i then -m else 0
  -- ∀ i ∈ I, def s_i (j : ℤ) : ℤ := if j = i then -m else 0
  -- How to do the summation to show sum with piecewise s_i is equal to - ma_{i_star}
  -- congr_arg (· + k) h      '''' with h as your hypothesis from previous line.
  -- Define k as a natural, equal to k = |m| + 1
  -- have name : statement := proof
  -- sufficies tactic?
  -- h

lemma max_value
{α : Type} (f : α → ℤ) {I : Set α} (hI : I.Finite) :
∃ (x : α), x ∈ I ∧ (∀ (x' : α), x' ∈ I → f (x') ≤ f x) := sorry

-- If 0 is a subsum of the coefficients, then E is PR
theorem thm_subsum_zero_implies_pr
{n : ℕ+} (coeff : Fin n → ℤ)
(h_zero_subsum : (0 : ℤ) ∈ def_set_of_subsums coeff) :
  def_PR coeff
:= by
  unfold def_PR
  intro r coloring
  unfold def_set_of_subsums at h_zero_subsum
  obtain ⟨I,I_none_empty,I_subsum⟩ :=  h_zero_subsum

  have assumption_from_Th19 : ∃ (i' : I), (coeff i' ≥ 1) := by
    have rev := I_subsum
    symm at rev
    let v := lemma_subsum_zero_implies_one_positive coeff rev (by sorry)
    simp_all only [ge_iff_le, Subtype.exists, exists_prop]
    obtain ⟨w, h⟩ := v
    obtain ⟨left, right⟩ := h
    simp_all only [gt_iff_lt]
    apply Exists.intro
    · apply And.intro
      on_goal 2 => { exact right}
      · simp_all only

  obtain ⟨i',hi'⟩ := assumption_from_Th19

  let  s := coeff i'
  -- this s = is ai*+

  let s : ℕ+ := by
    simp_all only [ge_iff_le]
    obtain ⟨val, property⟩ := i'
    simp_all only
    exact n

  have s_positive : (1 ≤ s) := by
    simp_all only [SetLike.eta, PNat.one_le, s]

  -- have s ≥ 1

  let J := { i : Fin n | i ∉ I}

  let aJ := ∑ (j : J), (coeff j)

  have assumption_from_Th20 : ∃ (t : Fin n → ℕ) ,(-s * aJ = ∑ (i ∈ I), (t i) *(coeff i)) := by sorry

  obtain ⟨t,ht⟩ := assumption_from_Th20

  have results_from_Th20 : ∃   (j :J), ∑(i : I),  t i * (coeff i) +∑ (j : J), s * (coeff j) = -s* aJ + s*aJ  := by sorry

  obtain ⟨j,hj⟩ := results_from_Th20

  have after_results : ∀  (c d :  ℤ)  , ∑(i : I), ( c + d * t i ) * (coeff i) + ∑ (j : J), d * s * (coeff j) = 0 := by sorry

  have emax2 : ∃(i : Fin n), ∀ (j : Fin n), t j ≤ t i := by
    exact Finite.exists_max t

  obtain ⟨imax,himax⟩ :=  emax2

  let k := 1 + t imax

  have hk : ∀ (i : Fin n), t i < k := by
   intro i
   unfold k
   specialize himax i
   grind


  obtain ⟨c , d, color, monof1 ,monof2⟩ := thm_inf_brauer ⟨k,by positivity⟩ s r coloring

  let x : Fin n → ℕ+ := by
    intro i
    by_cases iInI : i ∈ I
    · exact ⟨c+d * t i, by positivity⟩
    · exact ⟨d * s ,by positivity⟩

  have InJiffnotInI : ∀ (i : Fin n), i ∈ J ↔ ¬ (i ∈ I) := by
   intro i
   unfold J
   simp

  have xh : def_is_monochromatic x coloring := by
    unfold def_is_monochromatic
    use color
    intro i
    --unfold x
    by_cases  iInI : i ∈ I
    · have this : x i = ⟨c + d * t i, by positivity⟩ := by
        unfold x
        simp
        grind
      --follows from def of x
      rw [this]
      have that := monof2 ⟨t i, hk i⟩
      norm_cast at that
      simp only at that
      simp only [mul_comm]
      exact that
    · have this : x i = ⟨d * s ,by positivity⟩ := by
        unfold x
        simp
        tauto
      --follows from def of x
      rw [this]
      have that := monof1
      norm_cast at that
      simp only [mul_comm] at that
      exact that

  have xh2 :solves_linear_eqn coeff (NtoI x):= by
    unfold solves_linear_eqn
    specialize after_results c d

    --#check Finset.sum_add_sum_compl I (NtoI x)
    rw [(Finset.sum_add_sum_compl I (fun i ↦ (coeff i * (NtoI x i)))).symm]
    sorry

  use x
