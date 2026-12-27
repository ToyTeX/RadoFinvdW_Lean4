/-
Copyright (c) 2026 Stephanie Atherton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stephanie Atherton
-/
module

public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Data.PNat.Interval
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Tactic

/-!
# Van der Waerden's theorem

For positive integers `k` and `r`, we prove two forms of van der Waerden's theorem about
progressions `a, a + d, ..., a + (k - 1) * d` with `a` and `d` positive.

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

## Main definitions

* `IsMonochromatic`: all terms `x` of a finite sequence receive the same `coloring`.

## Main statements

* `exists_bound_monochromatic_progression`: The **finitary van der Waerden theorem**: there exists
 `N`, depending only on `k` and `r`, such that every coloring of `{1, ..., N}` with `r`
 colors contains a monochromatic arithmetic progression of length `k`.
* `exists_monochromatic_progression`: The **infinitary van der Waerden theorem**:  for every
coloring of `ℕ+` with `r` colors, there exist `a d : ℕ+` such that `a, a + d, ..., a + (k - 1) * d`
all have the same color.

## Implementation notes

The first statement follows from `Combinatorics.exists_mono_homothetic_copy`, a consequence of the
Hales–Jewett theorem. The second follows from the first by compactness.

## Tags

Ramsey theory, arithmetic progression

### References

* [V. Bergelson, F. K. Richter, *Van der Waerden's theorem on arithmetic progressions*]
  [BergelsonRichter2026]
-/

@[expose] public section

/-- A finite sequence `x` is monochromatic for `coloring` if there is a single color that
every term of `x` receives.  An arithmetic progression
is a typical example of a sequence where this predicate is applied. -/
def IsMonochromatic
{α β : Type} {n : Nat}
(x : Fin n → α) (coloring : α → β) : Prop :=
∃ (color : β), ∀ (i : Fin n), coloring (x i) = color

/-- The **infinitary van der Waerden theorem**: for every coloring of `ℕ+` with `r` colors,
there exist `a d : ℕ+` such that `a, a + d, ..., a + (k - 1) * d` all have the same color.
This follows from `Combinatorics.exists_mono_homothetic_copy`,
a consequence of the Hales–Jewett theorem. -/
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

/-- For any sequence `g` of `r`-colorings of `ℕ+`, there is an `r`-coloring `x` such that for
every `M`, some `g N` with `N ≥ M` agrees with `x` on `{1, ..., M}`. -/
lemma exists_limit_coloring {r : ℕ+}
    (g : ℕ+ → ℕ+ → {m : ℕ+ // m ≤ r}) :
    ∃ x : ℕ+ → {m : ℕ+ // m ≤ r},
      ∀ M : ℕ+, ∃ N ≥ M, ∀ m : ℕ+, m ≤ M → x m = g N m := by
  letI : TopologicalSpace {m : ℕ+ // m ≤ r} := ⊥
  haveI : DiscreteTopology {m : ℕ+ // m ≤ r} := ⟨rfl⟩
  haveI : Finite {m : ℕ+ // m ≤ r} := (Set.finite_Iic r).to_subtype
  /- By Tychonoff's theorem, the space of colorings is compact, so `g` has a cluster point. -/
  obtain ⟨x, -, hx⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (ℕ+ → {m : ℕ+ // m ≤ r}))).exists_mapClusterPt
      (f := Filter.atTop) (u := g) (by simp)
  refine ⟨x, fun M ↦ ?_⟩
  have hU : ∀ᶠ y in nhds x, ∀ m ∈ Set.Iic M, y m = x m := by
    rw [Filter.eventually_all_finite (Set.finite_Iic M)]
    intro m _
    exact (continuous_apply m).continuousAt.preimage_mem_nhds
      ((isOpen_discrete {x m}).mem_nhds rfl)
  obtain ⟨N, hN, h⟩ := Filter.frequently_atTop.1 (hx.frequently hU) M
  exact ⟨N, hN, fun m hm ↦ (h m hm).symm⟩


/-- The **finitary van der Waerden theorem**:  We assert the existence of a bound `N` such that
 any coloring of `{1, ..., N}` contains a monochromatic arithmetic progression of length `k`.
 We proceed by contradiction, assuming that no such bound exists.
 Then for every `N`, there is a coloring of `{1, ..., N}` with no
 monochromatic arithmetic progression of length `k`.   A compactness
argument (`exists_limit_coloring`) gives an `r`-coloring `x` of `ℕ+` that agrees with arbitrarily
late members of this family on any given initial segment. Applying the infinitary theorem, 
`x` has a monochromatic progression of length `k`, which is also monochromatic for
one of the chosen finite colorings, a contradiction. -/

theorem exists_bound_monochromatic_progression (k r : ℕ+) :
∃ (N : ℕ+), ∀ (coloring : {n : ℕ+ // n ≤ N} → {m : ℕ+ // m ≤ r}),
  ∃ (a d : ℕ+)
    (h_ad : ∀ (j : Fin k), (a : ℕ) + (j : ℕ) * (d : ℕ) ≤ (N : ℕ)),
  IsMonochromatic (fun (j : Fin k) ↦
    ⟨⟨a  + (j : ℕ) * (d: ℕ), by positivity⟩, h_ad j⟩) coloring := by
/-Otherwise, every `N` has a coloring with no monochromatic arithmetic progression of length `k`.-/
  by_contra h
  push Not at h
  choose bad hbad using h
/-Extend to a coloring of `ℕ+`.-/
  let g : ℕ+ → ℕ+ → {m : ℕ+ // m ≤ r} := fun N n ↦
  if hn : n ≤ N then bad N ⟨n, hn⟩ else ⟨1, PNat.one_le r⟩
  obtain ⟨x, hx⟩ := exists_limit_coloring g
  obtain ⟨a, d, color, hmono⟩ := exists_monochromatic_progression k r x
/-For every `M`, there exists `N ≥ M` such that `x` agrees with `g N` on the finite segment
`{1, ..., M}`.-/
  let M : ℕ+ := ⟨a + (k : ℕ) * d, by positivity⟩
  obtain ⟨N, hMN, hagree⟩ := hx M
  have hle (j : Fin k) : (a : ℕ) + (j : ℕ) * d ≤ M :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ j.is_lt.le) _
  have hN (j : Fin k) : (a : ℕ) + (j : ℕ) * d ≤ N :=
    (hle j).trans ((PNat.coe_le_coe _ _).2 hMN)
  refine hbad N a d hN ⟨color, fun j ↦ ?_⟩
  let p : ℕ+ := ⟨a + (j : ℕ) * d, by positivity⟩
  have hpM : p ≤ M := hle j
  have hpN : p ≤ N := hpM.trans hMN
  have hg : g N p = bad N ⟨p, hpN⟩ := dif_pos hpN
  exact hg.symm.trans ((hagree p hpM).symm.trans (hmono j))
