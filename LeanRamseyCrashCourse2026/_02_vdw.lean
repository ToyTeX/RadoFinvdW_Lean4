import LeanRamseyCrashCourse2026._01_defs
import Mathlib.Combinatorics.HalesJewett
set_option linter.style.emptyLine false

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




/- The infinitistic van der Waerden theorem implies the finitistic version.  We  prove this by
contrdiction and a compactness argument using the language of filters -/
--TO DO: USE COMPACTNESS TO PROVE FINITE VERSION FROM INFINITE VERSION
----NEXT STEP: Apply compactness to say that the image of cofinal F under gchooser has cluster pt!


/-- Finitistic VDW  with updated color function -/
theorem thm_fin_vdW_v2 (k r : ℕ+) :
∃ (N : ℕ+), ∀ (coloring : {n : ℕ+ // n ≤ N} → {m : ℕ+ // m ≤ r}),
  ∃ (a d : ℕ+)
    (h_ad : ∀ (j : Fin k), (a : ℕ) + (j : ℕ) * (d : ℕ) ≤ (N : ℕ)),
  def_is_monochromatic (fun (j : Fin k) ↦
    ⟨⟨a  + (j : ℕ) * (d: ℕ), by aesop⟩, h_ad j⟩) coloring := by
  by_contra h
  push Not at h
  have inf_vdW := thm_inf_vdW k r
  have neg_inf_vdW : ∃ (k r : ℕ+), ∃ (coloring : ℕ → Fin r), ∀ (a d : ℕ+),
   ∀ (i : Fin r), ∃  (j : Fin k), coloring (a + j * d) ≠ i := by
    simp_all only [ne_eq]
    sorry
  let chooser := fun N ↦ Classical.choose (h N)
  have chooser_property : ∀ (N : ℕ+), Not (∃ (a d : ℕ+)
  (h_ad : ∀ (j : Fin k), (a : ℕ) + (j : ℕ) * (d : ℕ) ≤ (N : ℕ)),
  def_is_monochromatic (fun (j : Fin k) ↦
    ⟨⟨a  + (j : ℕ) * (d: ℕ), by aesop⟩, h_ad j⟩) (chooser N)) := by
    sorry
  have g : ∀ (N : ℕ+), ∃ gn : {n : ℕ+ // n ≤ N} → {m : ℕ+ // m ≤ r}, ∀ (i : {n : ℕ+ // n ≤ N}),
  gn i = (chooser N) i := by
    intro N
    simp_all only [ne_eq, not_exists, Subtype.forall, chooser]
    apply Exists.intro
    · intro a b
      rfl
  let gchooser := fun N ↦  Classical.choose (g N)
  have gn_property : ∀ (N) (i : {n : ℕ+ // n ≤ N}), gchooser N i = (chooser N) i := by
    intro i i_1
    simp_all [chooser, gchooser]
    obtain ⟨val, property⟩ := i_1
    obtain ⟨w, h_1⟩ := neg_inf_vdW
    obtain ⟨w_1, h_1⟩ := h_1
    obtain ⟨w_2, h_1⟩ := h_1

    sorry



  sorry

--/Lemma for convergence that will be used in proof of Finitistic VDW -/
lemma lemma_convergence_in_seq_space {r : ℕ+} (g : ℕ → (ℕ → Fin r)) {x : ℕ → Fin r} (map : MapClusterPt x (Filter.atTop : Filter ℕ ) g) :
 ∀ M : ℕ , ∃ N : ℕ, ∀ m ≤ M, x m = g N  m  := by
  sorry
