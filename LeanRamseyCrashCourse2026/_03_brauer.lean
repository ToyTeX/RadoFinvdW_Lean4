import LeanRamseyCrashCourse2026._02_vdw

-- Base case for 1 color
lemma lemma_brauer_base (k s : ℕ+) :
  ∃ (N : ℕ+), ∀ (coloring : Fin N → Fin 1),
    ∃ (a d : ℕ+)
      (hsd : ↑s * ↑d  < ↑N)
      (had : ∀ (j : Fin k), ↑a + ↑j * ↑d < (N : ℕ))
      (color : Fin 1),
      coloring ⟨s * d, hsd⟩ = color ∧
      ∀ (j : Fin k), coloring ⟨a + j * d, had j⟩ = color := by
sorry

/-- Inductive step for brauer -/
lemma lemma_brauer_step (k s r : ℕ+)
  (IH : ∃ (N : ℕ+), ∀ (coloring : Fin N → Fin r),
    ∃ (a d : ℕ+)
      (hsd : ↑s * ↑d < ↑N)
      (had : ∀ (j : Fin k), ↑a + ↑j * ↑d < (N : ℕ))
      (color : Fin r),
      coloring ⟨s * d, hsd⟩ = color ∧
      ∀ (j : Fin k), coloring ⟨a + j * d, had j⟩ = color) :
  ∃ (N_next : ℕ+), ∀ (coloring : Fin N_next → Fin (r + 1)),
    -- Now just prove for r + 1
    sorry := by
sorry

-- Brauer's Theorem (Main Statement)
theorem thm_brauer (k s r : ℕ+) :
  ∃ (N : ℕ+), ∀ (coloring : Fin N → Fin r),
    ∃ (a d : ℕ+)
      (hsd : ↑s * ↑d < ↑N)
      (had : ∀ (j : Fin k), ↑a + ↑j * ↑d < (N : ℕ))
      (color : Fin r),
      coloring ⟨s * d, hsd⟩ = color ∧
      ∀ (j : Fin k), coloring ⟨a + j * d, had j⟩ = color := by
sorry
-- theorem thm_brauer
-- Bunch of typecasting issues above
