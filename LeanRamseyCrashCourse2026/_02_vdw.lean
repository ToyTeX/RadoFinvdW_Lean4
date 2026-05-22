import LeanRamseyCrashCourse2026._01_defs
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Topology.Compactness.Compact
/-- The infinitistic van der Waerden theorem -/

theorem thm_inf_vdW
(k r : ℕ+) :
∀ (coloring : ℕ+ → {m : ℕ+ // m ≤ r}), ∃ (a d : ℕ+),
def_is_monochromatic (fun (i : Fin k) ↦
 ⟨a + (i : ℕ) * d, by positivity⟩) coloring  :=
by
intro coloring --coloring function
classical
let c : ℕ → {m : ℕ+ // m ≤ r} :=
    fun n => coloring ⟨n + 1, by positivity⟩
/- let fin_coloring : {n : ℕ+ // n ≤ N} → {m : ℕ+ // m ≤ r} :=
    fun n =>
      let color : ℕ := coloring n
      have h_lt : color < (r : ℕ) := (coloring n).isLt

      ⟨⟨color + 1, by positivity⟩, by
      change color + 1 ≤ r
      omega⟩ -/

--obtain ⟨a, d, hd, hmono⟩ :=
 -- Combinatorics.exists_mono_homothetic_copy (S := (Finset.range r)) (C := coloring)
--have hmono := Combinatorics.exists_mono_homothetic_copy (Finset.range k)
--  (fun n => coloring ⟨n+1, Nat.succ_pos n⟩)


  --Combinatorics.exists_mono_homothetic_copy (k) coloring
--use what we just obtained in this theorem
--use ⟨a + d, by omega⟩, ⟨d, hdpos⟩, c
--intro i
-- simp so we no longer have a bunch of finset stuff
--simp_all only [PNat.mk_coe, Finset.mem_range, Order.lt_add_one_iff]
-- these are equal by distributive and associatve property
--have h_match : a + d + (i : ℕ) * d = d * ((i : ℕ) + 1) + a := by sorry
-- h match turns d + i * d to (i + 1) * d and swaps the order of the terms using associativity
--rw [h_match]
-- apply hmono, given the colirg in the goal, there is some s ≤ k, that s is i + 1 in our coloring
--apply hmono
-- i is less then k by def of fin
--exact i.is_lt
sorry

theorem thm_inf_vdW_old (k r : ℕ) : ∀ (coloring : ℕ → Fin r), ∃ (a d : ℕ+),
def_is_monochromatic (fun (i : Fin k) ↦ (a + i * d : ℕ)) coloring := by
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


section
-- variable (r : ℕ+)

local instance : TopologicalSpace ℕ+ := by
  sorry

local instance : TopologicalSpace {m : ℕ+ // m ≤ r} := ⊥

def X (r : ℕ+) := ℕ+ → {m : ℕ+ // m ≤ r}

local instance : TopologicalSpace (X r) := by
  sorry

-- Lemma for convergence...
lemma lemma_convergence_in_seq_space {r : ℕ+}
    (gp : ℕ+ → (ℕ+ → {m : ℕ+ // m ≤ r}))
    {x : (ℕ+ → {m : ℕ+ // m ≤ r})}
    (map : MapClusterPt x (Filter.atTop : Filter ℕ+) gp) :
    ∀ M : ℕ+, ∃ N ≥ M, ∀ m : ℕ+, m ≤ M → x m = gp N m := by
  -- proof here
   ---have hcompact := by
   -- exact IsCompact.exists_mapClusterPt (map)
  sorry

end



/-- Finitistic VDW  with updated color function -/
theorem thm_fin_vdW_v2 (k r : ℕ+) :
∃ (N : ℕ+), ∀ (coloring : {n : ℕ+ // n ≤ N} → {m : ℕ+ // m ≤ r}),
  ∃ (a d : ℕ+)
    (h_ad : ∀ (j : Fin k), (a : ℕ) + (j : ℕ) * (d : ℕ) ≤ (N : ℕ)),
  def_is_monochromatic (fun (j : Fin k) ↦
    ⟨⟨a  + (j : ℕ) * (d: ℕ), by aesop⟩, h_ad j⟩) coloring := by
  by_contra h
  push Not at h
  have inf_vdW := thm_inf_vdW
  have neg_inf_vdW : ∃ (k r : ℕ+), ∃ (coloring : ℕ+ → {m : ℕ+ // m ≤ r}), ∀ (a d : ℕ+),
   Not (def_is_monochromatic (fun (i : Fin k) ↦
   ⟨a + (i : ℕ) * d, by positivity⟩) coloring) := by
    use k
    use r
    let chooser := fun N ↦ Classical.choose (h N)
    have chooser_property : ∀ (N : ℕ+), Not (∃ (a d : ℕ+)
    (h_ad : ∀ (j : Fin k), (a : ℕ) + (j : ℕ) * (d : ℕ) ≤ (N : ℕ)),
    def_is_monochromatic (fun (j : Fin k) ↦
      ⟨⟨a  + (j : ℕ) * (d: ℕ), by aesop⟩, h_ad j⟩) (chooser N)) := by sorry
    have g : ∀ (N : ℕ+), ∃ gn :ℕ+ → {m : ℕ+ // m ≤ r}, ∀ (i : {n : ℕ+ // n ≤ N}),
    gn i = (chooser N) i := by
      intro N
      simp_all only [ne_eq, not_exists, Subtype.forall, chooser]
      apply Exists.intro
      · intro a b
        sorry
      sorry
    let gchooser := fun N ↦  Classical.choose (g N)
    have gn_property : ∀ (N) (i : {n : ℕ+ // n ≤ N}), gchooser N i = (chooser N) i := by
        intro i
        sorry
    let X := ℕ+ → {m : ℕ+ // m ≤ r}
    let s := (Set.univ : Set X)
    letI : TopologicalSpace {m : ℕ+ // m ≤ r} := ⊥
      --  infer_instance
    letI : TopologicalSpace X := Pi.topologicalSpace
      -- infer_instance

    -- letI : CompactSpace {m : ℕ+ // m ≤ r} := by sorry
      -- infer_instance

    letI : CompactSpace X := by sorry
      -- infer_instance

    have compacts : IsCompact s := by sorry
      -- simpa [s] using (isCompact_univ : IsCompact (Set.univ : Set X))

    have filtermap :
    Filter.map gchooser (Filter.atTop : Filter ℕ+) ≤ Filter.principal s := by
      sorry
    have existsclusterpt := IsCompact.exists_mapClusterPt (compacts) (filtermap)
    obtain ⟨coloring, x_in_s, map⟩ := existsclusterpt
      -- sorry
    have lemma_convergence :=
    lemma_convergence_in_seq_space (gp := gchooser) (x := coloring) (map := map)
    use coloring
    intro a d
    unfold def_is_monochromatic
    push Not
    intro color
    -- specialize lemma_convergence ⟨ (a + (Fin.last k : ℕ) * d), by positivity⟩
    -- obtain ⟨N, N_prop1, Nprop2⟩ := lemma_convergence
    -- have fm_gm : ∀ m : ℕ+, m ≤ ⟨a + (Fin.last k : ℕ), by positivity⟩ → coloring m = gchooser N m := by
    --   intro m hm
    --   exact Nprop2 m hm
    let n0 : ℕ+ := ⟨a + (Fin.last k : ℕ) * d, by positivity⟩
    specialize lemma_convergence n0
    obtain ⟨N, N_prop1, Nprop2⟩ := lemma_convergence
    have fm_gm : ∀ m : ℕ+, m ≤ n0 → coloring m = gchooser N m := by
      intro m hm
      exact Nprop2 m hm
    unfold def_is_monochromatic at chooser_property
    push Not at chooser_property
    have h_ad : ∀ (j : Fin k), (a : ℕ) + (j : ℕ) * (d : ℕ) ≤ (N : ℕ) := by
      intro j
      have h_le : a + (j : ℕ) * d ≤ a + (Fin.last k : ℕ) * d := by sorry
      sorry
    specialize chooser_property N a d h_ad color
    obtain ⟨i, hmon⟩ := chooser_property

    use i
    have h_pos : (a : ℕ) + (i : ℕ) * (d : ℕ) > 0 := by positivity
    have  is_int := ((a : ℕ) + (i : ℕ) * (d : ℕ) : ℕ)
    specialize gn_property N ⟨⟨(a : ℕ) + (i : ℕ) * (d : ℕ), by positivity⟩, by aesop⟩
    have leqn0 : (a : ℕ) + (i : ℕ) * (d : ℕ) ≤  n0 := by sorry
    specialize Nprop2 ⟨(a : ℕ) + (i : ℕ) * (d : ℕ), by positivity⟩ leqn0
    rw[Nprop2]
    rw[gn_property]
    exact hmon
  -- filepath: /_02_vdw.lean
-- ...existing code...
  rcases neg_inf_vdW with ⟨k0, r0, coloring0, hnoMono⟩
  rcases inf_vdW k0 r0 coloring0 with ⟨a0, d0, hmono⟩
  exact hnoMono a0 d0 hmono
