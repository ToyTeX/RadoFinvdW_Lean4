import LeanRamseyCrashCourse2026._02_vdw

-- Base case for 1 color
lemma lemma_brauer_base (k s : ℕ+) :
  ∃ (N : ℕ+), ∀ (coloring : Fin N → Fin 1),
    ∃ (a d : ℕ+)
      (h_sd : s * d  < N)
      (h_ad : ∀ (j : Fin k), a + ↑j * d < (N : ℕ))
      (color : Fin 1),
      coloring ⟨s * d, h_sd⟩ = color ∧
      ∀ (j : Fin k), coloring ⟨a + j * d, h_ad j⟩ = color := by
      set N := s*k + 1
      use ⟨N, by aesop⟩
      intro coloring
      set a := 1
      set d := 1
      use ⟨a, by decide⟩
      use ⟨d, by decide⟩
      have h_sd : s * d < N := by
        dsimp [N, d]
        simp
        have k : 1 ≤ (k : ℕ) := PNat.one_le k
        nlinarith
      use h_sd
      have h_ad : ∀ (j : Fin k), a + ↑j * d < (N : ℕ) := by
        intro j
        have k : 1 ≤ (k : ℕ) := PNat.one_le k
        have s : 1 ≤ (s : ℕ) := PNat.one_le s
        have small_j := j.isLt
        dsimp [N, d, a, k, s]
        nlinarith
      use h_ad
      set color := 0
      use ⟨color, by decide⟩
      dsimp [color]
      constructor
      · aesop
      · aesop

/-- Inductive step for brauer -/
/-
lemma lemma_brauer_step (k s r : ℕ+)
  (IH : ∃ (N : ℕ+), ∀ (coloring : Fin N → Fin r),
    ∃ (a d : ℕ+)
      (h_sd : s * d < N)
      (h_ad : ∀ (j : Fin k), a + ↑j * d < (N : ℕ))
      (color : Fin r),
      coloring ⟨s * d, h_sd⟩ = color ∧
      ∀ (j : Fin k), coloring ⟨a + j * d, h_ad j⟩ = color) :
  ∃ (N_next : ℕ+), ∀ (coloring : Fin N_next → Fin (r + 1)),
    ∃ (a d : ℕ+)
      (h_sd : s * d  < N_next)
      (h_ad : ∀ (j : Fin k), a + ↑j * d < (N_next : ℕ))
      (color : Fin (r + 1)),
      coloring ⟨s * d, h_sd⟩ = color ∧
      ∀ (j : Fin k), coloring ⟨a + j * d, h_ad j⟩ = color := by

        obtain ⟨B, hB⟩ := IH
        let k_vdw : ℕ+ := ⟨(k + s) * B + 1, by aesop⟩

        have vdW_app := thm_fin_vdW k_vdw (r + 1)
        obtain ⟨N_next, h_N_next⟩ := vdW_app
        use N_next

        intro coloring
        have vdW_mono := h_N_next coloring
        obtain ⟨c, d_prime, vdw_had, h_mono_AP⟩ := vdW_mono

        unfold def_is_monochromatic at h_mono_AP
        obtain ⟨color_AP, h_color_AP⟩ := h_mono_AP

        have get_vdw_bound (i : Fin B) : c + (s : ℕ) * ((i : ℕ) + 1) * (d_prime : ℕ) < (N_next : ℕ) := by
          have h_idx_lt : (s : ℕ) * ((i : ℕ) + 1) < (k_vdw : ℕ) := by
            dsimp [k_vdw]
            have i_lt_B := i.isLt
            nlinarith
          exact vdw_had ⟨(s : ℕ) * ((i : ℕ) + 1), h_idx_lt⟩

        have case_split :
        (∃ (i : Fin B), coloring ⟨s * (i + 1) * d_prime, by
          have h_bound := get_vdw_bound i
          nlinarith⟩ = color_AP)
        ∨
        (∀ (i : Fin B), coloring ⟨s * (i + 1) * d_prime, by
          have h_bound := get_vdw_bound i
          nlinarith⟩ ≠ color_AP) := by grind

        rcases case_split with ⟨i, hi⟩ | h_case2
        · let a := c
          let d : ℕ+ := ⟨(i + 1) * d_prime, by aesop⟩
          use a
          use d

          have h_sd : s * d < N_next := by
            change s * (d : ℕ) < N_next
            dsimp[a, d]
            have h_bound := get_vdw_bound i
            linarith

          use h_sd

          have h_ad : ∀ (j : Fin k), a + ↑j * d < (N_next : ℕ) := by
            intro j
            change (a : ℕ) + (j : ℕ) * (d : ℕ) < (N_next : ℕ)
            dsimp[a, d]
            have h_idx_lt : (j : ℕ) * ((i : ℕ) + 1) < (k_vdw : ℕ) := by
              dsimp [k_vdw]
              have i_lt_B := i.isLt
              have j_lt_k := j.isLt
              nlinarith
            have correct_bound := vdw_had ⟨(j : ℕ) * ((i : ℕ) + 1), h_idx_lt⟩
            linarith

          use h_ad

          use color_AP
          constructor
          · dsimp [d]
            simpa [Nat.mul_assoc] using hi
          · intro j
            dsimp [a, d]
            have h_idx_lt : (j : ℕ) * ((i : ℕ) + 1) < (k_vdw : ℕ) := by
              dsimp [k_vdw]
              have i_lt_B := i.isLt
              have j_lt_k := j.isLt
              nlinarith
            have new_bound := h_color_AP ⟨j * (i + 1), h_idx_lt⟩
            grind

        · let new_coloring : Fin B → Fin r := by
            intro fin_B
            let c := coloring ⟨s * (fin_B + 1) * d_prime, by
              have h_bound := get_vdw_bound fin_B
              omega⟩
            have h_neq : c ≠ color_AP := h_case2 fin_B
            exact if h_lt : c < (color_AP : ℕ) then
              ⟨c, by
                have h1 := color_AP.isLt
                linarith⟩
            else
              ⟨c - 1, by
                have h1 := c.isLt
                have h2 : c ≠ (color_AP : ℕ) := fun contra => h_neq (Fin.ext contra)
                omega⟩

          have IH_app := hB new_coloring
          obtain ⟨a_IH, d_IH, h_sd_IH, h_ad_IH, color_IH, h_color_sd, h_color_ad⟩ := IH_app

          let a : ℕ+ := ⟨a_IH * s * d_prime, by aesop⟩
          let d : ℕ+ := ⟨d_IH * s * d_prime, by aesop⟩

          use a
          use d

          have h_sd : s * d < N_next := by
            change (s : ℕ) * (d : ℕ) < (N_next : ℕ)
            dsimp [a, d]

            have h_idx_lt : (s : ℕ) * (d_IH : ℕ) * (s : ℕ) < (k_vdw : ℕ) := by
              dsimp [k_vdw]
              have h_sd_bound : (s : ℕ) * (d_IH : ℕ) < (B : ℕ) := h_sd_IH
              nlinarith

            have correct_bound := vdw_had ⟨(s : ℕ) * (d_IH : ℕ) * (s : ℕ), h_idx_lt⟩
            nlinarith

          use h_sd

          have h_ad : ∀ (j : Fin k), a + ↑j * d < (N_next : ℕ) := by
            intro j
            change (a : ℕ) + (j : ℕ) * (d : ℕ) < (N_next : ℕ)
            dsimp[a, d]
            have h_idx_lt : a_IH  * s  + ↑j  * d_IH * s  < (k_vdw : ℕ) := by
              dsimp [k_vdw]
              have h_ad_bound : (a_IH : ℕ) + (j : ℕ) * (d_IH : ℕ) < (B : ℕ) := h_ad_IH j
              nlinarith
            have correct_bound := vdw_had ⟨(a_IH : ℕ) * (s : ℕ) + (j : ℕ) * (d_IH : ℕ) * (s : ℕ), h_idx_lt⟩
            nlinarith

          use h_ad

          let final_color : Fin (r + 1) :=
            if h_lt : (color_IH : ℕ) < (color_AP : ℕ) then
              ⟨(color_IH : ℕ) , by omega⟩
            else
              ⟨(color_IH : ℕ) + 1, by omega⟩

          use final_color
          -- I BEG U WORK
          constructor
          · dsimp [d, final_color]
            have h_IH_sd := h_color_sd
            have sd_not_zero : (s : ℕ) * (d_IH : ℕ) ≠ 0 := by
              have s_pos := PNat.one_le s; have d_pos := PNat.one_le d_IH; aesop
            dsimp [new_coloring] at h_IH_sd


            split_ifs at h_IH_sd ⊢

            all_goals {aesop}

          · intro j
            dsimp [a, d, final_color]
            have h_IH_ad := h_color_ad j
            have ad_not_zero : (a_IH : ℕ) * (s : ℕ) + (j : ℕ) * (d_IH : ℕ) * (s : ℕ) ≠ 0 := by
              have a_pos := PNat.one_le a_IH; have s_pos := PNat.one_le s; aesop
            dsimp [new_coloring] at h_IH_ad
            split_ifs at h_IH_ad ⊢

            all_goals { grind }
-/
-- Brauer's Theorem (Main Statement)
theorem thm_brauer (k s r : ℕ+) :
  ∃ (N : ℕ+), ∀ (coloring : Fin N → Fin r),
    ∃ (a d : ℕ+)
      (h_sd : s * d  < N)
      (h_ad : ∀ (j : Fin k), a + ↑j * d < (N : ℕ))
      (color : Fin r),
      coloring ⟨s * d, h_sd⟩ = color ∧
      ∀ (j : Fin k), coloring ⟨a + j * d, h_ad j⟩ = color := by
    sorry
