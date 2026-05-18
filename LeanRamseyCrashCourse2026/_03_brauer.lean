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
lemma lemma_brauer_step (k s r : ℕ+)
  (IH : ∃ (N : ℕ+), ∀ (coloring : Fin N → Fin r),
    ∃ (a d : ℕ+)
      (h_sd : ↑s * ↑d < ↑N)
      (h_ad : ∀ (j : Fin k), ↑a + ↑j * ↑d < (N : ℕ))
      (color : Fin r),
      coloring ⟨s * d, h_sd⟩ = color ∧
      ∀ (j : Fin k), coloring ⟨a + j * d, h_ad j⟩ = color) :
  ∃ (N_next : ℕ+), ∀ (coloring : Fin N_next → Fin (r + 1)),
    -- Now just prove for r + 1
    sorry := by
sorry

-- Brauer's Theorem (Main Statement)
theorem thm_brauer (k s r : ℕ+) :
  ∃ (N : ℕ+), ∀ (coloring : Fin N → Fin r),
    ∃ (a d : ℕ+)
      (h_sd : ↑s * ↑d < ↑N)
      (h_ad : ∀ (j : Fin k), ↑a + ↑j * ↑d < (N : ℕ))
      (color : Fin r),
      coloring ⟨s * d, h_sd⟩ = color ∧
      ∀ (j : Fin k), coloring ⟨a + j * d, h_ad j⟩ = color := by
sorry
-- theorem thm_brauer
-- Bunch of typecasting issues above
