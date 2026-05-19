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
      (h_sd : s * d  < N)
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
        set k_vdw : ℕ+ := ⟨k.val * B.val + 1, by aesop⟩

        have vdW_app := thm_fin_vdW k_vdw (r + 1)
        obtain ⟨N_next, h_N_next⟩ := vdW_app
        use N_next

        intro coloring
        have vdW_mono := h_N_next coloring
        obtain ⟨c, d_prime, h_mono_AP⟩ := vdW_mono

        unfold def_is_monochromatic at h_mono_AP
        obtain ⟨color_AP, h_color_AP⟩ := h_mono_AP

        have case_split : (∃ (i : Fin B), coloring ⟨c + s * (i.val + 1) * d_prime.val, by sorry⟩ = color_AP) ∨ (∀ (i : Fin B.val), coloring ⟨c.val + s.val * (i.val + 1) * d_prime.val, by sorry⟩ ≠ color_AP) := by sorry

        rcases case_split with ⟨i, hi⟩ | h_case2
        · set a := c
          set d : ℕ+ := ⟨(i.val + 1) * d_prime.val, by aesop⟩
          use a
          use d

          have h_sd : s * d < N_next := by sorry
          use h_sd

          have h_ad : ∀ (j : Fin k), a + ↑j * d < (N_next : ℕ) := by sorry
          use h_ad

          use color_AP
          constructor
          · exact hi
          · intro j
            have h_ap_idx := h_color_AP ⟨j.val * (i.val + 1), by sorry⟩
            exact h_ap_idx

        · set new_coloring : Fin B → Fin r := sorry
          have IH_app := hB new_coloring
          obtain ⟨a_IH, d_IH, h_sd_IH, h_ad_IH, color_IH, h_color_sd, h_color_ad⟩ := IH_app

          set a : ℕ+ := ⟨c.val + a_IH.val * s.val * d_prime.val, by sorry⟩
          set d : ℕ+ := ⟨d_IH.val * s.val * d_prime.val, by sorry⟩

          use a
          use d

          have h_sd : s * d < N_next := by sorry
          use h_sd

          have h_ad : ∀ (j : Fin k), a + ↑j * d < (N_next : ℕ) := by sorry
          use h_ad

          set final_color : Fin (r + 1) := sorry
          use final_color

          constructor
          · sorry
          · sorry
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
-- theorem thm_brauer
-- Bunch of typecasting issues above
