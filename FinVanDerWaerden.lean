/-
Copyright (c) 2026 Stephanie Atherton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stephanie Atherton . . .
-/
 module

import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.PNat.Interval
import Mathlib.Tactic
import Mathlib.Topology.Compactness.Compact

 /-!
# The Finitary Van der Waerden's theorem

We prove the finitary version of Van der Waerden's theorem using a compactness argument
on the infinitary version. The infinitary version of Van der Waerden's theorem follows  as a
corollary from the Hales-Jewett theorem.  Our compactness argument allows us to deduce the existence
of finite monochromatic structures from the existence of infinite ones.

## Main results

* `Combinatorics.HalesJewett.exists_bound_monochromatic_progression`: The finitary Van der Waerden
theorem guaranteeing a bound for monochromatic progressions.

## Tags

Ramsey theory, arithmetic progression

### References

* {url}`https://arxiv.org/abs/2603.25922`
-/

-- The infinitistic van der Waerden theorem
def IsMonochromatic
{α β : Type} {n : Nat}
(x : Fin n → α) (coloring : α → β) : Prop :=
∃ (color : β), ∀ (i : Fin n), coloring (x i) = color

theorem exists_monochromatic_progression
(k r : ℕ+) :
∀ (coloring : ℕ+ → {m : ℕ+ // m ≤ r}), ∃ (a d : ℕ+),
IsMonochromatic (fun (i : Fin k) ↦
 ⟨a + (i : ℕ) * d, by positivity⟩) coloring  :=
by
intro coloring
obtain ⟨e, he, b, c, hmono⟩ :=
  Combinatorics.exists_mono_homothetic_copy (Finset.range k)
    (fun n : ℕ => coloring ⟨n + 1, Nat.succ_pos n⟩)
refine ⟨⟨b + 1, Nat.succ_pos b⟩, ⟨e, he⟩, c, fun i => ?_⟩
refine (congrArg coloring (Subtype.ext ?_)).trans (hmono i (Finset.mem_range.2 i.is_lt))
change b + 1 + (i : ℕ) * e = e * (i : ℕ) + b + 1
ring


/- The infinitistic van der Waerden theorem implies the finitistic version.  We  prove this by
contrdiction and a compactness argument using the language of filters -/
--TO DO: USE COMPACTNESS TO PROVE FINITE VERSION FROM INFINITE VERSION


section

local instance : TopologicalSpace {m : ℕ+ // m ≤ r} := ⊥

local instance : DiscreteTopology {m : ℕ+ // m ≤ r} := ⟨rfl⟩

-- Lemma for convergence.
-- Since x is a cluster point, gp N lands in that neighbourhood for arbitrarily large N.
lemma mapClusterPt_in_seq_space {r : ℕ+}
    (gp : ℕ+ → (ℕ+ → {m : ℕ+ // m ≤ r}))
    {x : (ℕ+ → {m : ℕ+ // m ≤ r})}
    (map : MapClusterPt x (Filter.atTop : Filter ℕ+) gp) :
    ∀ M : ℕ+, ∃ N ≥ M, ∀ m : ℕ+, m ≤ M → x m = gp N m := by
  intro M
  have hU : ∀ᶠ y in nhds x, ∀ m ∈ Set.Iic M, y m = x m := by
    rw [Filter.eventually_all_finite (Set.finite_Iic M)]
    intro m _
    exact (continuous_apply m).continuousAt.preimage_mem_nhds
      ((isOpen_discrete {x m}).mem_nhds rfl)
  obtain ⟨N, hN, h⟩ := Filter.frequently_atTop.1 (map.frequently hU) M
  exact ⟨N, hN, fun m hm => (h m hm).symm⟩

end

/-- Finitistic VDW  with updated color function -/
theorem exists_bound_monochromatic_progression (k r : ℕ+) :
∃ (N : ℕ+), ∀ (coloring : {n : ℕ+ // n ≤ N} → {m : ℕ+ // m ≤ r}),
  ∃ (a d : ℕ+)
    (h_ad : ∀ (j : Fin k), (a : ℕ) + (j : ℕ) * (d : ℕ) ≤ (N : ℕ)),
  IsMonochromatic (fun (j : Fin k) ↦
    ⟨⟨a  + (j : ℕ) * (d: ℕ), by aesop⟩, h_ad j⟩) coloring := by
  by_contra h
  push Not at h
  have inf_vdW := exists_monochromatic_progression
  have neg_inf_vdW : ∃ (k r : ℕ+), ∃ (coloring : ℕ+ → {m : ℕ+ // m ≤ r}), ∀ (a d : ℕ+),
   Not (IsMonochromatic (fun (i : Fin k) ↦
   ⟨a + (i : ℕ) * d, by positivity⟩) coloring) := by
    let chooser := fun N ↦ Classical.choose (h N)
    have chooser_property : ∀ (N : ℕ+), Not (∃ (a d : ℕ+)
        (h_ad : ∀ (j : Fin k), (a : ℕ) + (j : ℕ) * (d : ℕ) ≤ (N : ℕ)),
        IsMonochromatic (fun (j : Fin k) ↦
          ⟨⟨a + (j : ℕ) * (d : ℕ), by aesop⟩, h_ad j⟩) (chooser N)) := by
      intro N ⟨a, d, h_ad, hmono⟩
      exact Classical.choose_spec (h N) a d h_ad hmono
    have g : ∀ (N : ℕ+), ∃ gn : ℕ+ → {m : ℕ+ // m ≤ r},
        ∀ (i : {n : ℕ+ // n ≤ N}), gn i = (chooser N) i := by
      intro N
      refine ⟨fun n => if hn : n ≤ N then chooser N ⟨n, hn⟩ else ⟨1, PNat.one_le r⟩,
        fun i => ?_⟩
      exact dif_pos i.2
    let gChooser := fun N ↦ Classical.choose (g N)
    have gn_property : ∀ (N) (i : {n : ℕ+ // n ≤ N}), gChooser N
     i = (chooser N) i := by
      intro N i
      exact Classical.choose_spec (g N) i
-- The space of colorings is compact (true by Tychonoff's theorem).
-- We now use the compactness of the space of colorings to extract a cluster point of the sequence gChooser.
    letI : TopologicalSpace {m : ℕ+ // m ≤ r} := ⊥
    haveI : Finite {m : ℕ+ // m ≤ r} := by
      apply Finite.of_injective
        (fun m : {m : ℕ+ // m ≤ r} =>
          (⟨(m.1 : ℕ), Nat.lt_succ_of_le m.2⟩ : Fin ((r : ℕ) + 1)))
      intro a b h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg Fin.val h
    obtain ⟨coloring, -, map⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set (ℕ+ → {m : ℕ+ // m ≤ r}))).exists_mapClusterPt
        (f := Filter.atTop) (u := gChooser) (by simp)
    have lemma_convergence :=
    mapClusterPt_in_seq_space (gp := gChooser) (x := coloring) (map := map)
    refine ⟨k, r, coloring, ?_⟩
    intro a d
    unfold IsMonochromatic
    push Not
    intro color
    let n0 : ℕ+ := ⟨a + (Fin.last k : ℕ) * d, by positivity⟩
    specialize lemma_convergence n0
    obtain ⟨N, N_prop1, Nprop2⟩ := lemma_convergence
    unfold IsMonochromatic at chooser_property
    push Not at chooser_property
    have h_ad : ∀ (j : Fin k), (a : ℕ) + (j : ℕ) * (d : ℕ) ≤ (N : ℕ) := by
      intro j
      -- We need to show that (a : ℕ) + (j : ℕ) * (d : ℕ) ≤ N
      have h_le : (a : ℕ) + (j : ℕ) * (d : ℕ) ≤ (n0 : ℕ) := by
        refine Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _
        rw [Fin.val_last]
        exact j.is_lt.le
      exact h_le.trans ((PNat.coe_le_coe _ _).2 N_prop1)
    specialize chooser_property N a d h_ad color
    obtain ⟨i, hmon⟩ := chooser_property
    use i
    let p : ℕ+ := ⟨(a : ℕ) + (i : ℕ) * (d : ℕ), by positivity⟩
    have hp : p ≤ n0 := by
      refine (PNat.coe_le_coe _ _).1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
      rw [Fin.val_last]
      exact i.is_lt.le
    -- g(p) = g_N(p) = f_N(p)
    have heq : coloring p = chooser N ⟨p, h_ad i⟩ :=
      (Nprop2 p hp).trans (gn_property N ⟨p, h_ad i⟩)
    intro hcol
    exact hmon (heq.symm.trans hcol)
  rcases neg_inf_vdW with ⟨k0, r0, coloring0, hnoMono⟩
  rcases inf_vdW k0 r0 coloring0 with ⟨a0, d0, hmono⟩
  exact hnoMono a0 d0 hmono
