import LeanRamseyCrashCourse2026._01_defs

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
