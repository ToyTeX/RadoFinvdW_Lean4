import LeanRamseyCrashCourse2026._02_vdw
/-- Brauer Base Case -/
lemma lemma_brauer_base (k s : ℕ+) :
  ∃ (N : ℕ+), ∀ (coloring : {n : ℕ+ // n ≤ N} → {m : ℕ+ // m ≤ 1}),
    ∃ (a d : ℕ+)
      (h_sd : s * d ≤ N)
      (h_ad : ∀ (j : Fin k), a + (j: ℕ) * d ≤ N)
      (color : {m : ℕ+ // m ≤ 1}),
      coloring ⟨s * d, h_sd⟩ = color ∧
      ∀ (j : Fin k), coloring ⟨⟨a  + (j : ℕ) * d, by positivity⟩, h_ad j⟩ = color := by
  let N : ℕ+ := max s k
  use N
  intro coloring
  let a : ℕ+ := 1
  let d : ℕ+ := 1
  use a, d

  have h_sd : s * d ≤ N := by
    dsimp [N, d]
    aesop

  use h_sd

  have h_ad : ∀ (j : Fin k), a + (j: ℕ) * d ≤ N := by
    intro j
    have hj := j.isLt
    simp [N, a, d]
    have h1 : 1 + (j : ℕ) ≤ (k : ℕ) := by omega
    have h2 : (k : ℕ) ≤ (max s k : ℕ) := le_max_right s k
    exact Nat.le_trans h1 h2

  use h_ad

  let color : {m : ℕ+ // m ≤ 1} := ⟨1, by aesop⟩
  use color

  have h_color_eq : ∀ (c : {m : ℕ+ // m ≤ 1}), c = color := by aesop

  constructor
  · exact h_color_eq _
  · intro j
    exact h_color_eq _

/-- Brauer Inductive Case -/
lemma lemma_brauer_step (k s r : ℕ+)
  (IH : ∃ (N : ℕ+), ∀ (coloring : {n : ℕ+ // n ≤ N} → {m : ℕ+ // m ≤ r}),
    ∃ (a d : ℕ+)
      (h_sd : s * d ≤ N)
      (h_ad : ∀ (j : Fin k), a + (j : ℕ) * d ≤ N)
      (color : {m : ℕ+ // m ≤ r}),
      coloring ⟨s * d, h_sd⟩ = color ∧
      ∀ (j : Fin k), coloring ⟨⟨a + (j : ℕ) * d, by positivity⟩, h_ad j⟩ = color) :
  ∃ (N_next : ℕ+), ∀ (coloring : {n : ℕ+ // n ≤ N_next} → {m : ℕ+ // m ≤ r + 1}),
    ∃ (a d : ℕ+)
      (h_sd : s * d ≤ N_next)
      (h_ad : ∀ (j : Fin k), a + (j : ℕ) * d ≤ N_next)
      (color : {m : ℕ+ // m ≤ r + 1}),
      coloring ⟨s * d, h_sd⟩ = color ∧
      ∀ (j : Fin k), coloring ⟨⟨a + (j : ℕ) * d, by positivity⟩, h_ad j⟩ = color := by

  obtain ⟨B, hB⟩ := IH
  let v : ℕ+ := max s k * B
  let k_vdw : ℕ+ := v + 1

  have vdW_app := thm_fin_vdW_v2 k_vdw (r + 1)
  obtain ⟨N_next, h_N_next⟩ := vdW_app
  use N_next

  intro coloring
  have vdW_mono := h_N_next coloring
  obtain ⟨A, D, h_vdw_ad, h_mono_AP⟩ := vdW_mono

  unfold def_is_monochromatic at h_mono_AP
  obtain ⟨color_AP, h_color_AP⟩ := h_mono_AP

  -- The ONE transitivity block to rule them all
  have master_bound : ∀ (X Y : ℕ), X ≤ B → Y ≤ max s k → Y * X ≤ v := by
    intro X Y hX hY
    calc Y * X
      _ ≤ Y * B := Nat.mul_le_mul_left Y hX
      _ ≤ max s k * B := Nat.mul_le_mul_right B hY

  have h_vD_bound : v * (D : ℕ) < N_next := by
    have hj : v  < (k_vdw : ℕ) := by simp [k_vdw]
    have h_ad_v := h_vdw_ad ⟨v, hj⟩
    simp at h_ad_v
    have hA : 1 ≤ (A : ℕ) := PNat.one_le A
    omega

  -- I don't get why the n has to be cast, this random one off cast so that grind or
  -- linarith works will be seen here and there (Ex: LITERALLY RIGHT ABOVE)
  have get_vdw_bound (n : {n : ℕ+ // n ≤ B}) : s * (n : ℕ) * D ≤ N_next  := by
    have hX : n ≤ B := n.property
    have hY : s ≤ max s k := le_max_left s k
    have hb := master_bound n s hX hY
    have h_vD := h_vD_bound
    nlinarith

  have case_split :
    (∃ (n : {n : ℕ+ // n ≤ B}), coloring ⟨⟨(s : ℕ) * (n : ℕ) * (D : ℕ), by positivity⟩, get_vdw_bound n⟩ = color_AP) ∨
    -- Write this side as a strict literal negation so classical doesn't cry.professional_language
    ¬(∃ (n : {n : ℕ+ // n ≤ B}), coloring ⟨⟨(s : ℕ) * (n : ℕ) * (D : ℕ), by positivity⟩, get_vdw_bound n⟩ = color_AP) := Classical.em _

  rcases case_split with ⟨n, hn_color⟩ | h_case2
  · -- CASE A
    let a := A
    let d : ℕ+ := n * D
    use a, d

    -- Helper function b/c this gets repeated twice
    have h_idx_bound : ∀ (j : Fin k), (j : ℕ) * (n : ℕ) < (k_vdw : ℕ) := by
      intro j
      have hj := j.isLt
      have hX : (n : ℕ) ≤ (B : ℕ) := n.property
      have hY : (k : ℕ) ≤ (max s k : ℕ) := le_max_right s k
      have hb := master_bound (n : ℕ) (k : ℕ) hX hY
      have hn_pos : 1 ≤ (n : ℕ) := PNat.one_le n.val
      simp [k_vdw]
      nlinarith


    have h_sd : s * d ≤ N_next := by
      dsimp [d]
      rw [← mul_assoc]
      exact get_vdw_bound n

    use h_sd

    -- Sometimes you just gotta roll manually
    have h_ad : ∀ (j : Fin k), a + (j : ℕ) * d ≤ N_next := by
      intro j
      have h_vdw_bound := h_vdw_ad ⟨j * n, h_idx_bound j⟩
      dsimp [a, d]
      rw [← mul_assoc]
      exact h_vdw_bound

    use h_ad
    use color_AP
    constructor
    · dsimp [d]
      convert hn_color using 1
      congr
      apply Subtype.ext
      change (s : ℕ) * ((n : ℕ) * (D : ℕ)) = (s : ℕ) * (n : ℕ) * (D : ℕ)
      ring_nf
    · intro j
      dsimp [a, d]
      have h_idx := h_idx_bound j
      convert h_color_AP ⟨(j : ℕ) * (n : ℕ), h_idx⟩ using 1 -- Convert is perfect!
      ring_nf

  · -- CASE B
    -- Convert to a FOR ALL type statement by push magic
    push Not at h_case2
    let new_coloring : {n : ℕ+ // n ≤ B} → {m : ℕ+ // m ≤ r} := fun n => by
      let c := coloring ⟨⟨(s : ℕ) * (n : ℕ) * (D : ℕ), by positivity⟩, get_vdw_bound n⟩

      have h_neq : c ≠ color_AP:= h_case2 n

      have hc_pos  : 0 < (c : ℕ) := c.val.property
      have hc_le   : (c : ℕ) ≤ (r : ℕ) + 1 := c.property
      have hAP_pos : 0 < (color_AP : ℕ) := color_AP.val.property
      have hAP_le  : (color_AP : ℕ) ≤ (r : ℕ) + 1 := color_AP.property

      have h_neq_nat : (c : ℕ) ≠ (color_AP : ℕ) := by
        intro h_eq
        apply h_neq
        ext
        apply Subtype.ext --Apparently this is a stronger ext than just doing ext again like I wanted
        exact h_eq

      -- For some reason, you MUST explicitly "prove" h_le using by omega,
      -- and can't just put "by omega" in place of hle???
      exact if h_lt : (c : ℕ) < (color_AP : ℕ) then
        have h_le : (c : ℕ) ≤ (r : ℕ) := by omega
        ⟨⟨(c : ℕ), by positivity⟩, h_le⟩
      else
        have h_le : (c : ℕ) - 1 ≤ (r : ℕ) := by omega
        ⟨⟨(c : ℕ) - 1, by omega⟩, h_le⟩

    have IH_app := hB new_coloring
    obtain ⟨a_IH, d_IH, h_sd_IH, h_ad_IH, color_IH, h_color_sd, h_color_ad⟩ := IH_app

    let a := a_IH * s * D
    let d := d_IH * s * D
    use a, d

    have h_sd : s * d ≤ N_next := by
      dsimp [d]
      have h_vdw := get_vdw_bound ⟨s * d_IH, h_sd_IH⟩
      calc s * (d_IH * s * D)
        _ = s * (s * d_IH) * D := by ring
        _ ≤ N_next  := h_vdw

    use h_sd
    -- Deceptively, these are NOT the same as previously
    have h_ad : ∀ (j : Fin k), (a : ℕ) + (j : ℕ) * (d : ℕ) ≤ (N_next : ℕ) := by
      intro j
      dsimp [a, d]
      have h_vdw := get_vdw_bound ⟨⟨a_IH + (j : ℕ) * d_IH, by positivity⟩, h_ad_IH j⟩
      calc (a_IH : ℕ) * s * D + j * (d_IH * s* D)
        _ = s * (a_IH + j * d_IH) * D := by ring
        _ ≤ (N_next : ℕ) := h_vdw

    use h_ad

    let final_color : {m : ℕ+ // m ≤ r + 1} := by
      -- Good ol' if it ain't broke don't fix it, just do it again trick
      have hIH_le  : (color_IH : ℕ) ≤ (r : ℕ) := color_IH.property
      have hAP_le  : (color_AP : ℕ) ≤ (r : ℕ) + 1 := color_AP.property

      -- 2. Decouple the proofs from the constructors
      exact if h_lt : (color_IH : ℕ) < (color_AP : ℕ) then
        have h_le : (color_IH : ℕ) ≤ (r : ℕ) + 1 := by omega
        ⟨⟨(color_IH : ℕ), by positivity⟩, h_le⟩
      else
        have h_le  : (color_IH : ℕ) + 1 ≤ (r : ℕ) + 1 := by omega
        ⟨⟨(color_IH : ℕ) + 1, by positivity⟩, h_le⟩

    use final_color

    constructor
    · sorry
    · sorry


-- Brauer's Theorem (Main Statement)
theorem thm_brauer (k s r : ℕ+) :
  ∃ (N : ℕ+), ∀ (coloring : {n : ℕ+ // n ≤ N} → {m : ℕ+ // m ≤ r}),
    ∃ (a d : ℕ+)
      (h_sd : s * d ≤ N)
      (h_ad : ∀ (j : Fin k), a + (j : ℕ) * d ≤ N)
      (color : {m : ℕ+ // m ≤ r}),
      coloring ⟨s * d, h_sd⟩ = color ∧
      ∀ (j : Fin k), coloring ⟨⟨a + (j : ℕ) * d, by positivity⟩, h_ad j⟩ = color := by
  induction' r using PNat.recOn with r IH
    exact lemma_brauer_base k s
    exact lemma_brauer_step k s r IH
