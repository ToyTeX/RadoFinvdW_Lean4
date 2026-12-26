# Finitary Van der Waerden's Theorem Formalization

 **Van der Waerden's Theorem (vdW)** guarantees the existence of monochromatic arithmetic progressions (APs) over any finite coloring of the integers.  The theorem has both *infinitary* and *finitary* formulations and serves as a dependency for several major results in Ramsey Theory. The infinitary version guarantees the existence of arbitrarily long monochromatic APs over N+ and is deduced as a corollary in [Hales-Jewett.lean](https://github.com/leanprover-community/mathlib4/blob/fdeb93c1dc8f70bbe8a2aec134896d56e6af739e/Mathlib/Combinatorics/HalesJewett.lean).  Here, we resolve the remaining TODO of formalizing finitary vdW.  That is, we apply a compactness argument to prove the existence of a monochromatic AP of length k over a coloring of a finite segment of the positive integers [1, N].  

## Acknowledgements
This repository represents continued work from the Ramsey Theory and Lean program hosted at UMass Lowell in May 2026, supported by NSF Award No. 2418589.  We thank Daniel Glasscock for his mentorship, and Lauren Detmold and Angelina Blahodatna for their additional guidance and contributions.    

## Background
- I.B. Leader, *Ramsey Theory* Notes pp 4 -6, [https://www.dpmms.cam.ac.uk/~par31/notes/ramsey.pdf](https://www.dpmms.cam.ac.uk/~par31/notes/ramsey.pdf).
- Richard G. Swan, *Van der Waerden’s Theorem on Arithmetic Progressions* Expository Notes, [https://www.math.uchicago.edu/~swan/expo/vdW.pdf](http://www.math.uchicago.edu/~swan/expo/vdW.pdf).
- Veselin Jungic, *Introduction to Ramsey Theory: Lecture notes for undergraduate course* Pretext Book, [https://opentext.uleth.ca/Ramsey/book-1.html](https://opentext.uleth.ca/Ramsey/book-1.html).  
  
