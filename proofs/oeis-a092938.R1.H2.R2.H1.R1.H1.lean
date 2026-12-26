import OMAReductions.R_oeis_a092938_R1_H2_R2_H1_R1

/-
Credit: @Energetix39

Finite check: for every prime q ≤ 300 with q % 6 = 5 and 2 * q - 3 composite, one of
p = 3, 5, 11, 17, 23 works. The kernel evaluates the decision procedure.
-/

set_option maxRecDepth 100000 in
theorem OMA.small_cases : ∀ q ∈ Finset.range 301, q.Prime → q % 6 = 5 → ¬ (2 * q - 3).Prime →
    ∃ p ∈ ({3, 5, 11, 17, 23} : Finset ℕ), p < q ∧ p.Prime ∧ q < (2 * q - p).minFac ^ 2 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a092938_R1_H2_R2_H1_R1.H1 := by
  intro q hq hp h6 hc
  obtain ⟨p, _, hlt, hpp, hm⟩ := OMA.small_cases q (Finset.mem_range.mpr (by omega)) hp h6 hc
  exact ⟨p, hlt, hpp, hm⟩
