import LeanRamseyCrashCourse2026._01_defs
import Mathlib.Combinatorics.HalesJewett
/-- The infinitistic van der Waerden theorem -/
theorem thm_inf_vdW
(k r : ℕ) :
∀ (coloring : ℕ → Fin r), ∃ (a d : ℕ+),
def_is_monochromatic (fun (i : Fin k) ↦
 (a + i * d : ℕ)) coloring :=
by
intro coloring --coloring function
--obtain from mathlib vdw
obtain ⟨d, hdpos, a, c, hmono⟩ :=
  Combinatorics.exists_mono_homothetic_copy (Finset.range (k+1)) coloring
--use what we just obtained in this theorem
use ⟨a + d, by omega⟩, ⟨d, hdpos⟩, c
intro i
-- simp so we no longer have a bunch of finset stuff
simp_all only [PNat.mk_coe, Finset.mem_range, Order.lt_add_one_iff]
-- these are equal by distributive and associatve property
have h_match : a + d + (i : ℕ) * d = d * ((i : ℕ) + 1) + a := by ring
-- h match turns d + i * d to (i + 1) * d and swaps the order of the terms using associativity
rw [h_match]
-- apply hmono, given the colirg in the goal, there is some s ≤ k, that s is i + 1 in our coloring
apply hmono
-- i is less then k by def of fin
exact i.is_lt

/-- doesn't hacve updated color function, should work on v2 instead
The finitistic van der Waerden theorem -/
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
  have inf_vdW : ∃ (k r : ℕ+), ∃ (coloring : ℕ → Fin r), ∀ (a d : ℕ+),
   ∀ (i : Fin r), ∃  (j : Fin k), coloring (a + j * d) ≠ i := by
    sorry
  let chooser := fun N ↦ Classical.choose (h N)
  have chooser_property : ∀ (N : ℕ+), Not (∃ (a d : ℕ+)
  (h_ad : ∀ (j : Fin k), (a : ℕ) + (j : ℕ) * (d : ℕ) ≤ (N : ℕ)),
  def_is_monochromatic (fun (j : Fin k) ↦
    ⟨⟨a  + (j : ℕ) * (d: ℕ), by aesop⟩, h_ad j⟩) (chooser N)) := by sorry
  have g : ∀ (N : ℕ+), ∃ gn : {n : ℕ+ // n ≤ N} → {m : ℕ+ // m ≤ r}, ∀ (i : {n : ℕ+ // n ≤ N}),
  gn i = (chooser N) i := by
    intro N
    sorry
  let gchooser := fun N ↦  Classical.choose (g N)
  have gn_property : ∀ (N) (i : {n : ℕ+ // n ≤ N}), gchooser N i = (chooser N) i := by
      intro i
      sorry
  -- NEXT STEP: Apply compactness to say that the image of cofinal F under gchooser has cluster pt!
    --simp_all only [not_exists, Subtype.forall, chooser]
  --have inf_vdW := thm_inf_vdW k r
  sorry

lemma lemma_convergence_in_seq_space {r : ℕ+} (g : ℕ → (ℕ → Fin r)) {x : ℕ → Fin r} (map : MapClusterPt x (Filter.atTop : Filter ℕ ) g) :
 ∀ M : ℕ , ∃ N : ℕ, ∀ m ≤ M, x m = g N  m  := by
  sorry
