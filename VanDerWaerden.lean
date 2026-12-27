/-
Copyright (c) 2026 Stephanie Atherton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stephanie Atherton . . .
-/
module

public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Data.PNat.Interval
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Tactic

/-!
# Van der Waerden's theorem

We prove the finitary version of Van der Waerden's theorem using a compactness argument on
the infinitary version.


 **Van der Waerden's Theorem** guarantees the existence of monochromatic arithmetic progressions
 over any finite `r`-coloring of the integers.  The theorem has both *infinitary* and *finitary*
 formulations and serves as a dependency for several major results in Ramsey Theory.
 The infinitary version guarantees the existence of monochromatic arithmetic progressions of
 arbitrarily length and  follows as the corollary `exists_mono_homothetic_copy` from the
 Hales-Jewett theorem.  In the infinitary version, one considers the map `(ι → S) → M` sending `v`
to `∑ i : ι, v i`, which sends a combinatorial line to a homothetic copy of `S`.
Whenever a commutative monoid `M` is finitely colored and `S` is a finite
subset, there exists a monochromatic homothetic copy of `S`. See the proof of 
`Combinatorics.exists_mono_homothetic_copy` in `HalesJewett.lean` for details. Our
`exists_monochromatic_progression` theorem is a specific instance of this result applied to
 arithmetic progressions.

The infinitary van der Waerden theorem implies the finitary
`exists_bound_monochromatic_progression`, ensuring that for any given length and number of colors,
there exists a finite bound beyond which a monochromatic arithmetic progression must appear.
Thus, our compactness argument allows us to deduce the existence of finite monochromatic structures
over `{1, ..., N}` from the existence of infinite ones over `ℕ+` .

## Main results

* `exists_bound_monochromatic_progression`: The **finitary van der Waerden theorem**: there exists
 `N` such that every `r`-coloring of `{1, ..., N}` contains a monochromatic arithmetic
 progression of length `k`.
* `exists_monochromatic_progression`: The **infinitary van der Waerden theorem**: every `r`-coloring
 of `ℕ+` contains a monochromatic arithmetic progression of length `k`.

## Tags

Ramsey theory, arithmetic progression

### References

* [V. Bergelson, F. K. Richter, *Van der Waerden's theorem on arithmetic progressions*]
  [BergelsonRichter2026]
-/

@[expose] public section

/-- Predicate stating that a sequence is monochromatic under a given coloring.
It asserts that all elements of the sequence are assigned the same color. An arithmetic progression
is a typical example of a sequence where this predicate is applied. -/
def IsMonochromatic
{α β : Type} {n : Nat}
(x : Fin n → α) (coloring : α → β) : Prop :=
∃ (color : β), ∀ (i : Fin n), coloring (x i) = color

/-- There exists a monochromatic arithmetic progression of length `k` under a given
`r`-bounded coloring. This follows from `Combinatorics.exists_mono_homothetic_copy`,
 a consequence of theHales–Jewett theorem. -/
theorem exists_monochromatic_progression
(k r : ℕ+) :
/- An arithmetic progression is determined by its initial term `a` and
common difference `d`. -/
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


/-! This section contains the compactness argument to deduce the finitary Van der Waerden theorem
from the infinitary version.  The compactness argument is an essential ingredient
 that allows us to pass from infinite colorings to finite ones. We will use this argument to deduce
 the finitary Van der Waerden theorem. -/
section

local instance : TopologicalSpace {m : ℕ+ // m ≤ r} := ⊥

local instance : DiscreteTopology {m : ℕ+ // m ≤ r} := ⟨rfl⟩

/-- If `x` is a cluster point of a sequence of colorings `gp`, then for every `M` there is `N ≥ M`
 such that `gp N` agrees with `x` on all positive integers up to `M`.
 This is a key step in the compactness argument. -/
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

/-- We assert the existence of a bound `N` such that
 any coloring of `{1, ..., N}` contains a monochromatic arithmetic progression of length `k`.
 We proceed by contradiction, assuming that no such bound exists.
 Then for every `N` there is a coloring of `{1, ..., N}` with no
 monochromatic arithmetic progression of length `k`. We then construct an infinite coloring of the
positive integers that contradicts the infinitary Van der Waerden theorem. Therefore, our original
assumption must be false and hence there exists a bound `N` as claimed. The theorem thus establishes
the finitary Van der Waerden property for the given parameters `k` and `r`. -/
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
/- We now proceed to extract a cluster point of the sequence `gChooser` using the compactness of
the space of colorings.  An application of Tychonoff's theorem guarantees the existence of
such a cluster point.-/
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
/-We need to show that (a : ℕ) + (j : ℕ) * (d : ℕ) ≤ N.  This follows from the fact that n0 is
chosen to be larger than any such sum for j < k, and N ≥ n0.-/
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
/- We want to show that `coloring p = gChooser N p = chooser N p` agree on the value at p.
This follows from the definition of gChooser and the fact that p ≤ n0 ≤ N.-/
    have heq : coloring p = chooser N ⟨p, h_ad i⟩ :=
      (Nprop2 p hp).trans (gn_property N ⟨p, h_ad i⟩)
    intro hcol
    exact hmon (heq.symm.trans hcol)
  rcases neg_inf_vdW with ⟨k0, r0, coloring0, hnoMono⟩
  rcases inf_vdW k0 r0 coloring0 with ⟨a0, d0, hmono⟩
  exact hnoMono a0 d0 hmono
