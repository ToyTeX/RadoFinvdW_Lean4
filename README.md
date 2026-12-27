# Formalization of Van der Waerden's Theorem 

 *(We resolve the remaining Mathlib TODO of formalizing the finitary Van der Waerden's theorem by a compactness argument.)* 

We prove the finitary version of Van der Waerden's theorem using a compactness argument on
the infinitary version.

 **Van der Waerden's Theorem** guarantees the existence of monochromatic arithmetic progressions
 over any finite `r`-coloring of the integers.  The theorem has both *infinitary* and *finitary*
 formulations and serves as a dependency for several major results in Ramsey Theory.
 The infinitary version guarantees the existence of monochromatic arithmetic progressions of
 arbitrarily length and  follows as the corollary `exists_mono_homothetic_copy` from the
 [Hales-Jewett theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/HalesJewett.html).  In the infinitary version, one considers the map `(ι → S) → M` sending `v` to `∑ i : ι, v i`, which sends a combinatorial line to a homothetic copy of `S`.
Whenever a commutative monoid `M` is finitely colored and `S` is a finite subset, there exists a monochromatic homothetic copy of `S`. See the proof of `Combinatorics.exists_mono_homothetic_copy` in `HalesJewett.lean` for details. Our `exists_monochromatic_progression` theorem is a specific instance of this result applied to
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

## Acknowledgements
This repository represents continued work from the Ramsey Theory and Lean program hosted at UMass Lowell in May 2026, supported by NSF Award No. 2418589.  We thank Daniel Glasscock for his mentorship, and Lauren Detmold and Angelina Blahodatna for their additional guidance and contributions.    

## Background
- R. G. Swan, *Van der Waerden’s Theorem on Arithmetic Progressions* Expository Notes, [https://www.math.uchicago.edu/~swan/expo/vdW.pdf](http://www.math.uchicago.edu/~swan/expo/vdW.pdf).
- V. Bergelson and F. K. Richter, *Van der Waerden's theorem on arithmetic progressions*,[https://arxiv.org/abs/2603.25922](https://arxiv.org/abs/2603.25922).
- V. Jungic, *Introduction to Ramsey Theory: Lecture notes for undergraduate course* Pretext Book, [https://opentext.uleth.ca/Ramsey/book-1.html](https://opentext.uleth.ca/Ramsey/book-1.html). 

  
