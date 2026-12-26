# Rado's Theorem and Finitary Van der Waerden's Theorem Formalization Progress



**Rado's Theorem** in its single equation incarnation guarantees that any finite coloring of the natural numbers admits a monochromatic solution for a linear homogeneous equation in finite variables. At the higher dimensional level, it unifies both Schur's Theorem on the existence of a monochromatic solution x + y = z for a finite coloring of the positive integers and **Van der Waerden's Theorem (vdW)** on the existence of arbitrarily long monochromatic arithmetic progressions (also known as Infinitary vdW). Infinitary vdW is deduced from 'Hales-Jewett.lean`, but Rado's Theorem and its various dependencies remain unformalized.    Applying the 'Filter' structures of Mathlib in a compactness argument, we make progress towards the 'TODO' of deriving finitary from Infinitary vdW. The formalization of 'thm\_finitistic\_vdW' represents one of several advancements in our broader blueprint for Rado's Theorem. 

## Acknowledgements
This repository represents continued work from the Ramsey Theory and Lean program hosted at UMass Lowell in May 2026, supported by NSF Award No. 2418589.  It is not without the foundational efforts of  Lavish Kumar,  Viktor Micunovic, Devon Rimal, Christian Tagliamonte, and Nikolaos Tentas that this work could be continued.  We thank Daniel Glasscock for his mentorship throughout the program and acknowledge Lauren Detmold and Angelina Blahodatna for additional guidance and contributions.    
