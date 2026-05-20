import LeanRamseyCrashCourse2026._01_defs
import Mathlib.Combinatorics.HalesJewett
/-- The infinitistic van der Waerden theorem -/
theorem thm_inf_vdW
(k r : ℕ) :
∀ (coloring : ℕ → Fin r), ∃ (a d : ℕ+),
def_is_monochromatic (fun (i : Fin k) ↦
 (a + i * d : ℕ)) coloring :=
by
intro coloring
obtain ⟨d, hdpos, a, c, hmono⟩ :=
    Combinatorics.exists_mono_homothetic_copy
      (Finset.range k)
      coloring
simp_all only [gt_iff_lt, Finset.mem_range, smul_eq_mul]
use ⟨a + 1, Nat.succ_pos a⟩
use ⟨d + 1, Nat.succ_pos d⟩
simp_all only [PNat.mk_coe]
sorry
-- call exists_mono_homothetic_copy

--doesn't hacve updated color function, should work on v2 instead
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
  have g : ∀ (N : ℕ+), ∃ gn : ℕ → Fin r, ∀ (i : Fin N), gn i = (chooser N) i := by
    intro N
    sorry
  sorry


/- The infinitistic van der Waerden theorem implies the finitistic versionc prove by
contraposition and compactness -/

--TO DO: USE COMPACTNESS TO PROVE FINITE VERSION FROM INFINITE VERSION
-- WRITE PROOF IN OVERLEAF USING THAT NOTATION
--TO DO: SCAFFOLD PROOF FROM HALES-JEWETT IN MATHLIB

/-- Finitistic VDW but with updated color function -/
theorem thm_fin_vdW_v2 (k r : ℕ+) :
∃ (N : ℕ+), ∀ (coloring : {n : ℕ+ // n ≤ N} → {m : ℕ+ // m ≤ r}),
  ∃ (a d : ℕ+)
    (h_ad : ∀ (j : Fin k), (a : ℕ) + (j : ℕ) * (d : ℕ) ≤ (N : ℕ)),
  def_is_monochromatic (fun (j : Fin k) ↦
    ⟨⟨a  + (j : ℕ) * (d: ℕ), by aesop⟩, h_ad j⟩) coloring := by
  by_contra h
  push Not at h
  let chooser := fun N ↦ Classical.choose (h N)
  have chooser_property : ∀ (N : ℕ+), Not (∃ (a d : ℕ+)
  (h_ad : ∀ (j : Fin k), (a : ℕ) + (j : ℕ) * (d : ℕ) ≤ (N : ℕ)),
  def_is_monochromatic (fun (j : Fin k) ↦
    ⟨⟨a  + (j : ℕ) * (d: ℕ), by aesop⟩, h_ad j⟩) (chooser N)) := by sorry
  have g : ∀ (N : ℕ+), ∃ gn : {n : ℕ+ // n ≤ N} → {m : ℕ+ // m ≤ r}, ∀ (i : {n : ℕ+ // n ≤ N}),
  gn i = (chooser N) i := by
    intro N
    sorry
  simp_all only [not_exists, Subtype.forall, chooser]
  have inf_vdW := thm_inf_vdW k r
  
  sorry
