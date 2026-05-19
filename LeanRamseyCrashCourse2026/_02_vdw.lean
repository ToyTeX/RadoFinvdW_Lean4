import LeanRamseyCrashCourse2026._01_defs
/-- The infinitistic van der Waerden theorem -/
theorem thm_inf_vdW
(k r : ℕ+) :
∀ (coloring : ℕ+ → Fin r), ∃ (a d : ℕ+),
def_is_monochromatic (fun (i : Fin k) ↦
  ⟨a + i * d, by aesop⟩) coloring :=
by sorry
-- call exists_mono_homothetic_copy


/-- The finitistic van der Waerden theorem -/
theorem thm_fin_vdW
(k r : ℕ+) :
∃ (N : ℕ+), ∀ (coloring : Fin N → Fin r), ∃ (a d : ℕ+)
  (h_ad : ∀ (j : Fin k), a + ↑j * d < (N : ℕ)),
def_is_monochromatic (fun (j : Fin k) ↦
  ⟨a + j * d, h_ad j⟩) coloring :=
by
  by_contra h
  push Not at h
  have inf_vdW := thm_inf_vdW k r
  let chooser := fun N ↦ Classical.choose (h N)
  have chooser_property : ∀ (N : ℕ+), Not (∃ (a d : ℕ+)
  (h_ad : ∀ (j : Fin k), a + ↑j * d < (N : ℕ)),
  def_is_monochromatic (fun (j : Fin k) ↦ ⟨a + j * d, h_ad j⟩) (chooser N)) := by sorry
  have g : ∀ (N : ℕ+), ∃ gn : ℕ → Fin r, ∀ (i : Fin N), gn i = (chooser N) i := sorry
  sorry

/-- The infinitistic van der Waerden theorem implies the finitistic versionc prove by contraposition and compactness -/

--TO DO: USE COMPACTNESS TO PROVE FINITE VERSION FROM INFINITE VERSION
-- WRITE PROOF IN OVERLEAF USING THAT NOTATION
--TO DO: SCAFFOLD PROOF FROM HALES-JEWETT IN MATHLIB
example (a : ℕ) : ℕ := by
  exact a
